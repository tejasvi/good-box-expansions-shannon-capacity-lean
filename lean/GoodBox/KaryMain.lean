import GoodBox.KaryExp
import GoodBox.KaryBounds

/-!
# Theorem 4.6: `k`-ary good-box dimension and capacity bounds

This file proves `GoodBox.thm_kary_main : GoodBox.stmt_thm_kary_main` (`main.tex` l.537–573):
1. Equivalence of the expansion recurrence `f_n^{(k)}(1)`, the shifted recurrence `g_m(0)`, and
   `karyF k m` for `m = ⌈(n - 1) / (k - 1)⌉`.
2. Construction of the `k`-good box `B_k(n^{F_k(m)})` by repeated application of Proposition 4.5
   and Lemma 4.3, yielding `k^d + 1 ≤ indepNum (strongPow E_{(kn+1)/n} d)` and
   `k < (k^d + 1)^{1/d} ≤ shannonCap E_{(kn+1)/n}`.
3. Assembly of all three parts of Theorem 4.6 with `KaryBounds.lean`.
-/

namespace GoodBox
namespace KaryProof

/-! ### 1. Recurrences `karyBoxF` (`f_n^{(k)}`) and `karyG` (`g_m`) -/

/-- The expansion recurrence `f_n^{(k)}(a)`: `1` for `a ≥ n`, else `f(a + k - 1) + f(k * a)`. -/
def karyBoxF (k n a : ℕ) : ℕ :=
  if _h : 2 ≤ k ∧ 1 ≤ a ∧ a < n then
    karyBoxF k n (a + k - 1) + karyBoxF k n (k * a)
  else 1
termination_by n - a
decreasing_by
  · omega
  · have : 2 * a ≤ k * a := Nat.mul_le_mul_right a _h.1
    omega

lemma karyBoxF_pos (k n a : ℕ) : 1 ≤ karyBoxF k n a := by
  induction ha : n - a using Nat.strong_induction_on generalizing a with
  | h t ih =>
    unfold karyBoxF
    split_ifs with h
    · have h1 := ih (n - (a + k - 1)) (by omega) (a + k - 1) rfl
      omega
    · exact le_rfl

/-- The shifted recurrence `g_m(r)`: `1` for `r ≥ m`, else `g_m(r + 1) + g_m(k * r + 1)`. -/
def karyG (k m r : ℕ) : ℕ :=
  if _h : 2 ≤ k ∧ r < m then
    karyG k m (r + 1) + karyG k m (k * r + 1)
  else 1
termination_by m - r
decreasing_by
  · omega
  · have : 2 * r ≤ k * r := Nat.mul_le_mul_right r _h.1
    omega

lemma ceilDiv_le_iff {a b r : ℕ} (hb : 1 ≤ b) :
    (a + b - 1) / b ≤ r ↔ a ≤ b * r := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : b * r + (b - 1) = b * r + b - 1 := by omega
  omega

lemma karyBoxF_eq_karyG {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (r : ℕ) :
    karyBoxF k n (1 + (k - 1) * r) = karyG k ((n - 1 + (k - 1) - 1) / (k - 1)) r := by
  set m := (n - 1 + (k - 1) - 1) / (k - 1)
  have hiff : ∀ t : ℕ, 1 + (k - 1) * t < n ↔ t < m := fun t => by
    have hge : m ≤ t ↔ n - 1 ≤ (k - 1) * t := ceilDiv_le_iff (by omega)
    constructor
    · intro hlt; by_contra hge'; exact absurd (hge.mp (not_lt.mp hge')) (by omega)
    · intro hlt; by_contra hge'; exact absurd (hge.mpr (by omega)) (not_le.mpr hlt)
  induction hd : m - r using Nat.strong_induction_on generalizing r with
  | h d ih =>
    by_cases hr : r < m
    · have ha_lt : 1 + (k - 1) * r < n := (hiff r).mpr hr
      have hstep1 : 1 + (k - 1) * r + k - 1 = 1 + (k - 1) * (r + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      have hstep2 : k * (1 + (k - 1) * r) = 1 + (k - 1) * (k * r + 1) := by
        calc k * (1 + (k - 1) * r) = k + (k - 1) * (k * r) := by ring
          _ = 1 + (k - 1) + (k - 1) * (k * r) := by omega
          _ = 1 + (k - 1) * (k * r + 1) := by ring
      conv_lhs => unfold karyBoxF
      conv_rhs => unfold karyG
      simp only [hk, ha_lt, hr, Nat.le_add_right 1, and_self, ↓reduceDIte, hstep1, hstep2]
      have h1 := ih (m - (r + 1)) (by omega) (r + 1) rfl
      have h2 := ih (m - (k * r + 1)) (by
        have : 2 * r ≤ k * r := Nat.mul_le_mul_right r hk
        omega) (k * r + 1) rfl
      rw [h1, h2]
    · have ha_ge : ¬ (1 + (k - 1) * r < n) := fun h => hr ((hiff r).mp h)
      conv_lhs => unfold karyBoxF
      conv_rhs => unfold karyG
      simp [ha_ge, hr]

lemma karyG_diff_eq {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (r : ℕ) :
    karyG k m r = karyG k (m - 1) r +
      if r < m then karyG k ((m - 1 + k - 1) / k) r else 0 := by
  set L := (m - 1 + k - 1) / k
  have hL_le : L ≤ m - 1 := by
    rw [ceilDiv_le_iff (by omega)]
    exact Nat.le_mul_of_pos_left (m - 1) (by omega)
  have hL_iff : ∀ t : ℕ, k * t + 1 < m ↔ t < L := fun t => by
    have hge : L ≤ t ↔ m - 1 ≤ k * t := ceilDiv_le_iff (by omega)
    constructor
    · intro hlt; by_contra hge'; exact absurd (hge.mp (not_lt.mp hge')) (by omega)
    · intro hlt; by_contra hge'; exact absurd (hge.mpr (by omega)) (not_le.mpr hlt)
  induction hd : m - r using Nat.strong_induction_on generalizing r with
  | h d ih =>
    by_cases hrm : r < m
    · simp only [hrm, ↓reduceIte]
      by_cases hrm1 : r = m - 1
      · subst hrm1
        have hkr : ¬ (k * (m - 1) + 1 < m) := fun h => by
          have := (hL_iff (m - 1)).mp h; omega
        have hLge : ¬ (m - 1 < L) := by omega
        conv_lhs => unfold karyG
        simp only [hk, hrm, and_self, ↓reduceDIte]
        have hg1 : karyG k m (m - 1 + 1) = 1 := by
          unfold karyG; simp [show ¬ (m - 1 + 1 < m) by omega]
        have hg2 : karyG k m (k * (m - 1) + 1) = 1 := by unfold karyG; simp [hkr]
        have hg3 : karyG k (m - 1) (m - 1) = 1 := by unfold karyG; simp
        have hg4 : karyG k L (m - 1) = 1 := by unfold karyG; simp [hLge]
        rw [hg1, hg2, hg3, hg4]
      · have hr_lt1 : r < m - 1 := by omega
        have hr1_lt : r + 1 < m := by omega
        have ih1 := ih (m - (r + 1)) (by omega) (r + 1) rfl
        simp only [hr1_lt, ↓reduceIte] at ih1
        by_cases hrL : r < L
        · have hkr_lt : k * r + 1 < m := (hL_iff r).mpr hrL
          have ih2 := ih (m - (k * r + 1)) (by
            have : 2 * r ≤ k * r := Nat.mul_le_mul_right r hk
            omega) (k * r + 1) rfl
          simp only [hkr_lt, ↓reduceIte] at ih2
          conv_lhs => unfold karyG
          simp only [hk, hrm, and_self, ↓reduceDIte]
          have hgm1 : karyG k (m - 1) r =
              karyG k (m - 1) (r + 1) + karyG k (m - 1) (k * r + 1) := by
            conv_lhs => unfold karyG
            simp [hk, hr_lt1]
          have hgL : karyG k L r = karyG k L (r + 1) + karyG k L (k * r + 1) := by
            conv_lhs => unfold karyG
            simp [hk, hrL]
          rw [ih1, ih2, hgm1, hgL]
          ring
        · have hkr_ge : ¬ (k * r + 1 < m) := fun h => hrL ((hL_iff r).mp h)
          have hkr_ge1 : ¬ (k * r + 1 < m - 1) := by omega
          have hL1 : ¬ (r + 1 < L) := by omega
          conv_lhs => unfold karyG
          simp only [hk, hrm, and_self, ↓reduceDIte]
          have hgm1 : karyG k (m - 1) r =
              karyG k (m - 1) (r + 1) + karyG k (m - 1) (k * r + 1) := by
            conv_lhs => unfold karyG
            simp [hk, hr_lt1]
          have hg2m : karyG k m (k * r + 1) = 1 := by unfold karyG; simp [hkr_ge]
          have hg2m1 : karyG k (m - 1) (k * r + 1) = 1 := by unfold karyG; simp [hkr_ge1]
          have hgLr : karyG k L r = 1 := by unfold karyG; simp [hrL]
          have hgLr1 : karyG k L (r + 1) = 1 := by unfold karyG; simp [hL1]
          rw [ih1, hgm1, hg2m, hg2m1, hgLr, hgLr1]
    · simp only [hrm, ↓reduceIte, add_zero]
      have hrm1 : ¬ (r < m - 1) := by omega
      conv_lhs => unfold karyG
      conv_rhs => unfold karyG
      simp [hrm, hrm1]

lemma karyG_zero_eq_karyF {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : karyG k m 0 = karyF k m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · unfold karyG; rw [karyF_zero]; simp
    · have hdiff := karyG_diff_eq hk (Nat.succ_pos m) 0
      simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_one] at hdiff
      rw [hdiff, karyF_succ hk m, ih m (Nat.lt_succ_self m)]
      have hlt : (m + k - 1) / k < m + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : m * 2 ≤ m * k := Nat.mul_le_mul_left m hk
        have : (m + 1) * k = m * k + k := by ring
        omega
      rw [ih _ hlt]

lemma karyBoxF_one_eq_karyF {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    karyBoxF k n 1 = karyF k ((n - 1 + (k - 1) - 1) / (k - 1)) := by
  have h := karyBoxF_eq_karyG hk hn 0
  simp only [mul_zero, add_zero] at h
  rw [h, karyG_zero_eq_karyF hk]

/-! ### 2. Good-box induction for `B_k(n^{f_n^{(k)}(1)})` -/

lemma isKGoodBox_of_sum_karyBoxF {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∀ M d : ℕ, ∀ ns : Fin d → ℕ, (∀ i, 1 ≤ ns i) →
      (∑ i : Fin d, karyBoxF k n (ns i)) - d = M →
      IsKGoodBox k ns → IsKGoodBox k (fun _ : Fin (∑ i : Fin d, karyBoxF k n (ns i)) => n) := by
  intro M
  induction M with
  | zero =>
    intro d ns hns hM hgood
    have hge1 : ∀ i : Fin d, 1 ≤ karyBoxF k n (ns i) := fun i => karyBoxF_pos k n (ns i)
    have hsum_ge : d ≤ ∑ i : Fin d, karyBoxF k n (ns i) := by
      calc d = ∑ _i : Fin d, 1 := by simp
        _ ≤ ∑ i : Fin d, karyBoxF k n (ns i) := Finset.sum_le_sum fun i _ => hge1 i
    have hsum_eq : ∑ i : Fin d, karyBoxF k n (ns i) = d := by omega
    have hall_ge : ∀ i : Fin d, n ≤ ns i := by
      intro i
      by_contra hlt
      have hf2 : 2 ≤ karyBoxF k n (ns i) := by
        unfold karyBoxF
        simp only [hk, hns i, not_le.mp hlt, and_self, ↓reduceDIte]
        have := karyBoxF_pos k n (ns i + k - 1)
        have := karyBoxF_pos k n (k * ns i)
        omega
      have hgt : d < ∑ j : Fin d, karyBoxF k n (ns j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : d - 1 ≤ ∑ j ∈ Finset.univ.erase i, karyBoxF k n (ns j) := by
          calc d - 1 = (Finset.univ.erase i).card := by simp
            _ = ∑ _j ∈ Finset.univ.erase i, 1 := by simp
            _ ≤ ∑ j ∈ Finset.univ.erase i, karyBoxF k n (ns j) :=
                Finset.sum_le_sum fun j _ => hge1 j
        have hd1 : 1 ≤ d := Fin.pos i
        omega
      omega
    have hdown : IsKGoodBox k (fun _ : Fin d => n) :=
      lem_kary_down k d ns (fun _ => n) hk (fun i => ⟨hn, hall_ge i⟩) hgood
    let e : Fin (∑ i : Fin d, karyBoxF k n (ns i)) ≃ Fin d := finCongr hsum_eq
    exact isKGoodBox_reindex e (fun _ => n) hdown
  | succ M ih =>
    intro d ns hns hM hgood
    have hex : ∃ i₀ : Fin d, ns i₀ < n := by
      by_contra h
      have h1 : ∀ i : Fin d, karyBoxF k n (ns i) = 1 := fun i => by
        unfold karyBoxF
        simp [show ¬ (ns i < n) from fun hlt => h ⟨i, hlt⟩]
      have hsum : ∑ i : Fin d, karyBoxF k n (ns i) = d := by simp [h1]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    rcases d with _ | r
    · exact Fin.elim0 i₀
    · -- Swap `i₀` to `Fin.last r`
      let sw : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap i₀ (Fin.last r)
      let ns₁ : Fin (r + 1) → ℕ := ns ∘ sw
      have hgood₁ : IsKGoodBox k ns₁ := isKGoodBox_reindex sw ns hgood
      have hlast : ns₁ (Fin.last r) = ns i₀ := by simp [ns₁, sw]
      have hns₁_pos : ∀ i, 1 ≤ ns₁ i := fun i => hns (sw i)
      have hsum₁ : ∑ i : Fin (r + 1), karyBoxF k n (ns₁ i) =
          ∑ i : Fin (r + 1), karyBoxF k n (ns i) :=
        Equiv.sum_comp sw (fun i => karyBoxF k n (ns i))
      -- Expand last coordinate via Proposition 4.5
      let a := ns i₀ + k - 1
      let b := k * ns i₀
      have hexp : IsKExpansion k (ns₁ (Fin.last r)) a b := by
        rw [hlast]; exact prop_kary_exp k (ns i₀) hk (hns i₀)
      let ns₂ : Fin (r + 2) → ℕ := Fin.snoc (Fin.snoc (fun i : Fin r => ns₁ i.castSucc) a) b
      have hgood₂ : IsKGoodBox k ns₂ := isKGoodBox_comp_exp ns₁ hgood₁ hexp
      have hns₂_pos : ∀ i : Fin (r + 2), 1 ≤ ns₂ i := fun i => by
        refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i
        · simp only [ns₂, Fin.snoc_last, b]
          have : 1 * 1 ≤ k * ns i₀ := Nat.mul_le_mul (by omega) (hns i₀)
          omega
        · simp only [ns₂, Fin.snoc_castSucc, Fin.snoc_last, a]; omega
        · simp only [ns₂, Fin.snoc_castSucc]; exact hns₁_pos t.castSucc
      have hsum₂ : ∑ i : Fin (r + 2), karyBoxF k n (ns₂ i) =
          ∑ i : Fin (r + 1), karyBoxF k n (ns i) := by
        rw [← hsum₁, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [ns₂, Fin.snoc_last, Fin.snoc_castSucc]
        have hf_unfold : karyBoxF k n (ns₁ (Fin.last r)) =
            karyBoxF k n a + karyBoxF k n b := by
          rw [hlast]
          conv_lhs => unfold karyBoxF
          simp [hk, hns i₀, hi₀, a, b]
        rw [hf_unfold]
        ring
      have hM₂ : (∑ i : Fin (r + 2), karyBoxF k n (ns₂ i)) - (r + 2) = M := by omega
      have hres := ih (r + 2) ns₂ hns₂_pos hM₂ hgood₂
      exact isKGoodBox_reindex (finCongr hsum₂.symm) (fun _ => n) hres

end KaryProof

open KaryProof

/-- **Theorem 4.6** (`thm:kary-main`): `k`-ary good-box dimension `d_n^{(k)} = F_k(⌈(n-1)/(k-1)⌉)`,
independence number and Shannon capacity lower bounds for `E_{(kn+1)/n}`, and explicit two-sided
bounds on `log F_k(m)`. -/
theorem thm_kary_main : stmt_thm_kary_main := by
  refine ⟨?_, fun k m hk hm => karyF_log_upper hk hm,
    fun k m hk hmk2 hmbig => karyF_log_lower hk hmk2 hmbig⟩
  intro k n hk hn
  set m := (n - 1 + (k - 1) - 1) / (k - 1)
  set d := karyF k m
  have hfeq : ∑ _i : Fin 1, karyBoxF k n 1 = d := by
    simp [d, m, karyBoxF_one_eq_karyF hk hn]
  have hgood : IsKGoodBox k (fun _ : Fin d => n) := by
    have h1 := isKGoodBox_of_sum_karyBoxF (k := k) (n := n) hk hn
      ((∑ _i : Fin 1, karyBoxF k n 1) - 1) 1 (fun _ => 1) (fun _ => le_rfl) rfl (isKGoodBox_one hk)
    exact isKGoodBox_reindex (finCongr hfeq.symm) (fun _ => n) h1
  have hind : k ^ d + 1 ≤ indepNum (strongPow (fracGraph (k * n + 1) n) d) :=
    lem_kary_link k d (fun _ => n) hk (fun _ => hn) hgood
  have hd_pos : 1 ≤ d := karyF_pos k m
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd_pos)
  have hstrict : (k : ℝ) < (((k : ℝ) ^ d + 1) ^ ((1 : ℝ) / (d : ℝ))) := by
    calc (k : ℝ) = ((k : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
            mul_one_div_cancel hdR_pos.ne', Real.rpow_one]
      _ < (((k : ℝ) ^ d + 1) ^ ((1 : ℝ) / (d : ℝ))) :=
          Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity)
  have hcap : (((k : ℝ) ^ d + 1) ^ ((1 : ℝ) / (d : ℝ))) ≤ shannonCap (fracGraph (k * n + 1) n) := by
    have : NeZero (k * n + 1) := ⟨Nat.succ_ne_zero _⟩
    have hc : (k : ℝ) ^ d + 1 ≤ (indepNum (strongPow (fracGraph (k * n + 1) n) d) : ℝ) := by
      exact_mod_cast hind
    exact le_shannonCap_of_indepNum hd_pos (by positivity) hc
  exact ⟨hgood, hind, hstrict, hcap⟩

end GoodBox
