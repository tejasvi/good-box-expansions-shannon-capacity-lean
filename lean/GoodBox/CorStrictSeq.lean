import GoodBox.Spec3
import GoodBox.KaryLink
import GoodBox.ZhuMain
import GoodBox.TorusEmb
import GoodBox.CircleCors

/-!
# Corollary 3.6 decreasing rational sequence (`GoodBox.cor_strict_seq`)

This file proves `GoodBox.cor_strict_seq : GoodBox.stmt_cor_strict_seq` (`main.tex` l.418–424):
given right-continuity of `q ↦ Θ(E_q)` on `ℚ_{≥ 2}`, for every integer `k ≥ 2` and for `5 / 2`
there exists a strictly decreasing rational sequence `r_j ↘ a / b` along which `Θ(E_{r_j})` is
strictly decreasing.

The proof assembles four ingredients:
1. `shannonCap_fracGraph_int`: `Θ(E_k) = k` for every integer `k ≥ 2`.
2. `shannonCap_fracGraph_5_2`: Lovász's theorem `Θ(C_5) = Θ(E_{5/2}) = √5`, proved via an explicit
   algebraic umbrella representation in `ℝ^3` and its `d`-fold tensor powers.
3. Strict right-increase `Θ(E_a) < Θ(E_q)` for `q > a` at `a = k` and `a = 5 / 2`, obtained from
   `GoodBox.cor_strict_attained_of`, `GoodBox.thm_finite_power_of`, `GoodBox.thm_zhu_main_of`,
   `GoodBox.lem_bracelet_lift`, `GoodBox.lem_torus_emb`, `GoodBox.lem_kary_link`, and
   `GoodBox.lem_kary_down`.
4. `exists_strictAnti_seq_of_rightCont`: recursive extraction of a strictly decreasing rational
   sequence `r_j ↘ a` with `StrictAnti (Θ ∘ r)` from right-continuity and strict right-increase.
-/

namespace GoodBox
namespace StrictSeqProof

open BraceletProof

/-! ### 1. Exact Shannon capacity of `E_k` (`k ≥ 2`) -/

lemma fracGraph_one_not_adj {k : ℕ} (hk : 2 ≤ k) (u v : ZMod k) :
    ¬ (fracGraph k 1).Adj u v := by
  have : NeZero k := ⟨by omega⟩
  rintro ⟨hne, hlt⟩
  have h0 : circDist k u v = 0 := by omega
  unfold circDist at h0
  have hmin : (u - v).val = 0 ∨ (v - u).val = 0 := by
    rcases le_total (u - v).val (v - u).val with h | h
    · left; rwa [min_eq_left h] at h0
    · right; rwa [min_eq_right h] at h0
  rcases hmin with h | h
  · have hz : u - v = 0 := by rw [← ZMod.natCast_zmod_val (u - v), h, Nat.cast_zero]
    exact hne (sub_eq_zero.mp hz)
  · have hz : v - u = 0 := by rw [← ZMod.natCast_zmod_val (v - u), h, Nat.cast_zero]
    exact hne (sub_eq_zero.mp hz).symm

lemma indepNum_strongPow_fracGraph_int {k d : ℕ} (hk : 2 ≤ k) :
    indepNum (strongPow (fracGraph k 1) d) = k ^ d := by
  have : NeZero k := ⟨by omega⟩
  have hcard : Fintype.card (Fin d → ZMod k) = k ^ d := by
    rw [Fintype.card_pi]
    simp [ZMod.card]
  have hle : indepNum (strongPow (fracGraph k 1) d) ≤ k ^ d := by
    rw [← hcard]; exact indepNum_le_card _
  have hge : k ^ d ≤ indepNum (strongPow (fracGraph k 1) d) := by
    have hind : (strongPow (fracGraph k 1) d).IsIndepSet
        ((Finset.univ : Finset (Fin d → ZMod k)) : Set _) := by
      intro x _ y _ hxy hadj
      apply hxy
      funext r
      rcases hadj.2 r with heq | hradj
      · exact heq
      · exact absurd hradj (fracGraph_one_not_adj hk _ _)
    have h1 := le_indepNum_of_isIndepSet hind
    rwa [Finset.card_univ, hcard] at h1
  exact le_antisymm hle hge

lemma shannonCap_fracGraph_int {k : ℕ} (hk : 2 ≤ k) :
    shannonCap (fracGraph k 1) = (k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have hterm : ∀ d : ℕ, 1 ≤ d →
      ((indepNum (strongPow (fracGraph k 1) d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) = (k : ℝ) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [indepNum_strongPow_fracGraph_int hk, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg k), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨(k : ℝ), 1, le_rfl, (hterm 1 le_rfl).symm⟩ ?_
    rintro r ⟨d, hd, rfl⟩
    rw [hterm d hd]
  · exact le_csSup (bddAbove_shannonCap_set (fracGraph k 1)) ⟨1, le_rfl, (hterm 1 le_rfl).symm⟩

/-! ### 2. Lovász's theorem `Θ(E_{5/2}) = √5` -/

noncomputable def s5 : ℝ := Real.sqrt 5
noncomputable def umbA : ℝ := Real.sqrt s5⁻¹
noncomputable def umbB : ℝ := Real.sqrt (1 - s5⁻¹)
noncomputable def pentC1 : ℝ := (s5 - 1) / 4
noncomputable def pentC2 : ℝ := -(s5 + 1) / 4
noncomputable def pentS1 : ℝ := Real.sqrt ((5 + s5) / 8)
noncomputable def pentS2 : ℝ := Real.sqrt ((5 - s5) / 8)

lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma s5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)

lemma s5_gt_one : 1 < s5 := by nlinarith [s5_sq, s5_pos]

lemma s5_lt_five : s5 < 5 := by nlinarith [s5_sq, s5_pos]

lemma umbA_sq : umbA ^ 2 = s5⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr s5_pos.le)

lemma umbB_sq : umbB ^ 2 = 1 - s5⁻¹ := by
  have hlt : s5⁻¹ < 1 := inv_lt_one_of_one_lt₀ s5_gt_one
  exact Real.sq_sqrt (by linarith)

lemma pentS1_sq : pentS1 ^ 2 = (5 + s5) / 8 :=
  Real.sq_sqrt (by linarith [s5_pos])

lemma pentS2_sq : pentS2 ^ 2 = (5 - s5) / 8 :=
  Real.sq_sqrt (by linarith [s5_lt_five])

lemma pentS1_mul_pentS2 : pentS1 * pentS2 = s5 / 4 := by
  rw [pentS1, pentS2, ← Real.sqrt_mul (by linarith [s5_pos])]
  have h : (5 + s5) / 8 * ((5 - s5) / 8) = (s5 / 4) ^ 2 := by nlinarith [s5_sq]
  rw [h, Real.sqrt_sq (by linarith [s5_pos])]

lemma pent_norm1 : pentC1 ^ 2 + pentS1 ^ 2 = 1 := by
  rw [pentS1_sq]; dsimp only [pentC1]; nlinarith [s5_sq]

lemma pent_norm2 : pentC2 ^ 2 + pentS2 ^ 2 = 1 := by
  rw [pentS2_sq]; dsimp only [pentC2]; nlinarith [s5_sq]

lemma umb_orth : umbA ^ 2 + umbB ^ 2 * pentC2 = 0 := by
  rw [umbA_sq, umbB_sq]
  dsimp only [pentC2]
  apply mul_left_cancel₀ s5_pos.ne'
  rw [mul_zero]
  have hmul : s5 * s5⁻¹ = 1 := mul_inv_cancel₀ s5_pos.ne'
  have hexp : s5 * (s5⁻¹ + (1 - s5⁻¹) * (-(s5 + 1) / 4)) =
      (s5 * s5⁻¹) + (s5 - s5 * s5⁻¹) * (-(s5 + 1) / 4) := by ring
  rw [hexp, hmul]
  nlinarith [s5_sq]

lemma pent_dot_13 : pentC1 * pentC2 - pentS1 * pentS2 = pentC2 := by
  rw [pentS1_mul_pentS2]; dsimp only [pentC1, pentC2]; nlinarith [s5_sq]

lemma pent_dot_14 : pentC1 ^ 2 - pentS1 ^ 2 = pentC2 := by
  rw [pentS1_sq]; dsimp only [pentC1, pentC2]; nlinarith [s5_sq]

/-- Orthonormal umbrella representation of `C_5 = fracGraph 5 2` in `ℝ^3` with handle `(1, 0, 0)`. -/
noncomputable def umbVec (x : ZMod 5) : Fin 3 → ℝ :=
  match x.val with
  | 0 => ![umbA, umbB, 0]
  | 1 => ![umbA, umbB * pentC1, umbB * pentS1]
  | 2 => ![umbA, umbB * pentC2, umbB * pentS2]
  | 3 => ![umbA, umbB * pentC2, -(umbB * pentS2)]
  | _ => ![umbA, umbB * pentC1, -(umbB * pentS1)]

noncomputable def umbDot (x y : ZMod 5) : ℝ :=
  ∑ t : Fin 3, umbVec x t * umbVec y t

lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  decide +revert

lemma zmod5_val_eq :
    (0 : ZMod 5).val = 0 ∧ (1 : ZMod 5).val = 1 ∧ (2 : ZMod 5).val = 2 ∧
    (3 : ZMod 5).val = 3 ∧ (4 : ZMod 5).val = 4 := by decide

lemma umbVec_zero (x : ZMod 5) : umbVec x 0 = umbA := by
  have ⟨h0, h1, h2, h3, h4⟩ := zmod5_val_eq
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    simp [umbVec, h0, h1, h2, h3, h4]

lemma umbDot_self (x : ZMod 5) : umbDot x x = 1 := by
  have hab : umbA ^ 2 + umbB ^ 2 = 1 := by rw [umbA_sq, umbB_sq]; ring
  have ⟨h0, h1, h2, h3, h4⟩ := zmod5_val_eq
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
  · simp only [umbDot, Fin.sum_univ_three, umbVec, h0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hab
  · simp only [umbDot, Fin.sum_univ_three, umbVec, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hab + umbB ^ 2 * pent_norm1
  · simp only [umbDot, Fin.sum_univ_three, umbVec, h2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hab + umbB ^ 2 * pent_norm2
  · simp only [umbDot, Fin.sum_univ_three, umbVec, h3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hab + umbB ^ 2 * pent_norm2
  · simp only [umbDot, Fin.sum_univ_three, umbVec, h4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hab + umbB ^ 2 * pent_norm1

lemma umbDot_nonadj {x y : ZMod 5} (hne : x ≠ y) (hnadj : ¬ (fracGraph 5 2).Adj x y) :
    umbDot x y = 0 := by
  have ⟨h0, h1, h2, h3, h4⟩ := zmod5_val_eq
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases y with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact absurd ⟨hne, by decide⟩ hnadj
    | (dsimp only [umbDot]; rw [Fin.sum_univ_three];
       dsimp only [umbVec];
       try rw [h0]
       try rw [h1]
       try rw [h2]
       try rw [h3]
       try rw [h4]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
       first
         | linear_combination umb_orth
         | linear_combination umb_orth + umbB ^ 2 * pent_dot_13
         | linear_combination umb_orth + umbB ^ 2 * pent_dot_14)

noncomputable def umbTensor (d : ℕ) (x : Fin d → ZMod 5) (f : Fin d → Fin 3) : ℝ :=
  ∏ r : Fin d, umbVec (x r) (f r)

def handleVec (d : ℕ) (f : Fin d → Fin 3) : ℝ :=
  if f = (fun _ => (0 : Fin 3)) then 1 else 0

lemma umbTensor_dot (d : ℕ) (x y : Fin d → ZMod 5) :
    ∑ f : Fin d → Fin 3, umbTensor d x f * umbTensor d y f =
      ∏ r : Fin d, umbDot (x r) (y r) := by
  calc ∑ f : Fin d → Fin 3, umbTensor d x f * umbTensor d y f
      = ∑ f : Fin d → Fin 3, ∏ r : Fin d, (umbVec (x r) (f r) * umbVec (y r) (f r)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only [umbTensor]
        rw [← Finset.prod_mul_distrib]
    _ = ∏ r : Fin d, umbDot (x r) (y r) := by
        symm
        exact Fintype.prod_sum (fun r t => umbVec (x r) t * umbVec (y r) t)

lemma umbTensor_dot_self (d : ℕ) (x : Fin d → ZMod 5) :
    ∑ f : Fin d → Fin 3, umbTensor d x f * umbTensor d x f = 1 := by
  rw [umbTensor_dot]
  simp [umbDot_self]

lemma umbTensor_dot_nonadj {d : ℕ} {x y : Fin d → ZMod 5}
    (hne : x ≠ y) (hnadj : ¬ (strongPow (fracGraph 5 2) d).Adj x y) :
    ∑ f : Fin d → Fin 3, umbTensor d x f * umbTensor d y f = 0 := by
  have hex : ∃ r : Fin d, x r ≠ y r ∧ ¬ (fracGraph 5 2).Adj (x r) (y r) := by
    by_contra hall
    apply hnadj
    refine ⟨hne, fun r => ?_⟩
    by_cases hxr : x r = y r
    · exact Or.inl hxr
    · right
      by_contra hna
      exact hall ⟨r, hxr, hna⟩
  obtain ⟨r₀, hxr, hna⟩ := hex
  rw [umbTensor_dot]
  exact Finset.prod_eq_zero (Finset.mem_univ r₀) (umbDot_nonadj hxr hna)

lemma card_indepSet_c5_pow_le {d : ℕ} {S : Finset (Fin d → ZMod 5)}
    (hS : (strongPow (fracGraph 5 2) d).IsIndepSet (S : Set _)) :
    (S.card : ℝ) ≤ s5 ^ d := by
  let B : (Fin d → Fin 3) → ℝ := fun f => ∑ x ∈ S, umbA ^ d * umbTensor d x f
  have hnonneg : 0 ≤ ∑ f : Fin d → Fin 3, (handleVec d f - B f) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ f : Fin d → Fin 3, (handleVec d f - B f) ^ 2 =
      (∑ f : Fin d → Fin 3, (handleVec d f) ^ 2) -
      2 * (∑ f : Fin d → Fin 3, handleVec d f * B f) +
      (∑ f : Fin d → Fin 3, (B f) ^ 2) := by
    simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ f : Fin d → Fin 3, (handleVec d f) ^ 2 = 1 := by
    have hsq : ∀ f : Fin d → Fin 3, (handleVec d f) ^ 2 = handleVec d f := fun f => by
      dsimp only [handleVec]; split_ifs <;> norm_num
    simp_rw [hsq, handleVec]
    rw [Finset.sum_ite_eq']
    simp
  have h2 : ∑ f : Fin d → Fin 3, handleVec d f * B f = (S.card : ℝ) * (umbA ^ 2) ^ d := by
    have hmul : ∀ f : Fin d → Fin 3,
        handleVec d f * B f = if f = (fun _ => (0 : Fin 3)) then B f else 0 := fun f => by
      dsimp only [handleVec]; split_ifs <;> ring
    simp_rw [hmul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only [B]
    have hval : ∀ x ∈ S, umbA ^ d * umbTensor d x (fun _ => (0 : Fin 3)) = (umbA ^ 2) ^ d := by
      intro x _
      have ht0 : umbTensor d x (fun _ => (0 : Fin 3)) = umbA ^ d := by
        dsimp only [umbTensor]
        simp [umbVec_zero]
      rw [ht0, ← mul_pow, sq]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ f : Fin d → Fin 3, (B f) ^ 2 = (S.card : ℝ) * (umbA ^ 2) ^ d := by
    calc ∑ f : Fin d → Fin 3, (B f) ^ 2
        = ∑ f : Fin d → Fin 3, ∑ x ∈ S, ∑ y ∈ S,
            (umbA ^ d * umbTensor d x f) * (umbA ^ d * umbTensor d y f) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          dsimp only [B]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ x ∈ S, ∑ y ∈ S,
            (umbA ^ 2) ^ d * (∑ f : Fin d → Fin 3, umbTensor d x f * umbTensor d y f) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          have hpow : umbA ^ d * umbA ^ d = (umbA ^ 2) ^ d := by rw [← mul_pow, sq]
          linear_combination umbTensor d x f * umbTensor d y f * hpow
      _ = ∑ x ∈ S, (umbA ^ 2) ^ d := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.sum_eq_single x]
          · rw [umbTensor_dot_self, mul_one]
          · intro y hy hyx
            have hnadj : ¬ (strongPow (fracGraph 5 2) d).Adj x y :=
              hS (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hyx.symm
            rw [umbTensor_dot_nonadj hyx.symm hnadj, mul_zero]
          · intro hnx; exact absurd hx hnx
      _ = (S.card : ℝ) * (umbA ^ 2) ^ d := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle1 : (S.card : ℝ) * (umbA ^ 2) ^ d ≤ 1 := by linarith
  have hsd_pos : 0 < s5 ^ d := pow_pos s5_pos d
  have hmul := mul_le_mul_of_nonneg_right hle1 hsd_pos.le
  rw [umbA_sq, inv_pow, mul_assoc, inv_mul_cancel₀ hsd_pos.ne', mul_one, one_mul] at hmul
  exact hmul

lemma shannonCap_fracGraph_5_2 : shannonCap (fracGraph 5 2) = Real.sqrt 5 := by
  refine le_antisymm ?_ ?_
  · have hne_cap : {r : ℝ | ∃ d : ℕ, 1 ≤ d ∧
        r = ((indepNum (strongPow (fracGraph 5 2) d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))}.Nonempty :=
      ⟨((indepNum (strongPow (fracGraph 5 2) 1) : ℝ)) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)), 1, le_rfl, rfl⟩
    refine csSup_le hne_cap ?_
    rintro r ⟨d, hd, rfl⟩
    have hne_ind : {n : ℕ | ∃ S : Finset (Fin d → ZMod 5),
        S.card = n ∧ (strongPow (fracGraph 5 2) d).IsIndepSet (S : Set _)}.Nonempty :=
      ⟨0, ∅, rfl, by simp⟩
    obtain ⟨S, hScard, hSind⟩ := Nat.sSup_mem hne_ind (bddAbove_indepSet_cards _)
    have hcard_le : (indepNum (strongPow (fracGraph 5 2) d) : ℝ) ≤ s5 ^ d := by
      have hEq : indepNum (strongPow (fracGraph 5 2) d) = S.card := hScard.symm
      rw [hEq]
      exact card_indepSet_c5_pow_le hSind
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ((indepNum (strongPow (fracGraph 5 2) d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
        ≤ (s5 ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by positivity)
      _ = s5 ^ ((d : ℝ) * ((1 : ℝ) / (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul s5_pos.le]
      _ = Real.sqrt 5 := by
          rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]; rfl
  · let Φ : ZMod 5 → (Fin 2 → ZMod 5) := fun j => ![j, 2 * j]
    have hΦ_inj : Function.Injective Φ := by
      intro j₁ j₂ h
      simpa [Φ] using congrFun h 0
    have hdec : ∀ j₁ j₂ : ZMod 5, j₁ ≠ j₂ →
        ¬ ((j₁ = j₂ ∨ circDist 5 j₁ j₂ < 2) ∧
           (2 * j₁ = 2 * j₂ ∨ circDist 5 (2 * j₁) (2 * j₂) < 2)) := by decide
    have hind : (strongPow (fracGraph 5 2) 2).IsIndepSet
        ((Finset.univ.image Φ : Finset _) : Set _) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j₂, _, rfl⟩
      have hj : j₁ ≠ j₂ := fun h => hxy (by rw [h])
      have h0 : j₁ = j₂ ∨ circDist 5 j₁ j₂ < 2 := by
        rcases hadj.2 0 with heq | hlt
        · exact Or.inl (by simpa [Φ] using heq)
        · exact Or.inr (by simpa [Φ] using hlt.2)
      have h1 : 2 * j₁ = 2 * j₂ ∨ circDist 5 (2 * j₁) (2 * j₂) < 2 := by
        rcases hadj.2 1 with heq | hlt
        · exact Or.inl (by simpa [Φ] using heq)
        · exact Or.inr (by simpa [Φ] using hlt.2)
      exact hdec j₁ j₂ hj ⟨h0, h1⟩
    have h5 : (5 : ℝ) ≤ (indepNum (strongPow (fracGraph 5 2) 2) : ℝ) := by
      have hcard : (Finset.univ.image Φ).card = 5 := by
        rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, ZMod.card]
      exact_mod_cast hcard ▸ le_indepNum_of_isIndepSet hind
    rw [Real.sqrt_eq_rpow]
    simpa [Nat.cast_ofNat] using le_shannonCap_of_indepNum (d := 2) (by norm_num) (by norm_num) h5

/-! ### 3. Rational extraction from right-continuity and strict right-increase -/

lemma rat_ge_two_num_den {q : ℚ} (hq : (2 : ℚ) ≤ q) :
    1 ≤ q.num.toNat ∧ 1 ≤ q.den ∧ (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
  have hden : 1 ≤ q.den := q.den_pos
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hnum_q : (0 : ℚ) < (q.num : ℚ) := by
    have hmul : (q.num : ℚ) = q * (q.den : ℚ) := by
      have hdiv : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      calc (q.num : ℚ) = (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) :=
            (div_mul_cancel₀ _ hden_pos.ne').symm
        _ = q * (q.den : ℚ) := by rw [hdiv]
    rw [hmul]
    exact mul_pos (lt_of_lt_of_le (by norm_num) hq) hden_pos
  have hnum_pos : (0 : ℤ) < q.num := by exact_mod_cast hnum_q
  have hnum_ge : 1 ≤ q.num.toNat := by omega
  have htoNat : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  refine ⟨hnum_ge, hden, ?_⟩
  rw [Rat.cast_def]
  have hcast : (q.num.toNat : ℝ) = (q.num : ℝ) := by exact_mod_cast htoNat
  rw [hcast]

lemma step_of_rightCont {Θ : ℚ → ℝ} {a : ℚ}
    (hrc : ∀ ε > 0, ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, a < q → q < a + δ → |Θ q - Θ a| < ε)
    (hgt : ∀ q : ℚ, a < q → Θ a < Θ q)
    (j : ℕ) (x : {q : ℚ // a < q}) :
    ∃ y : {q : ℚ // a < q}, y.1 < x.1 ∧ y.1 < a + 1 / ((j + 1 : ℕ) : ℚ) ∧ Θ y.1 < Θ x.1 := by
  have hε : 0 < Θ x.1 - Θ a := sub_pos.mpr (hgt x.1 x.2)
  obtain ⟨δ, hδ_pos, hδ⟩ := hrc (Θ x.1 - Θ a) hε
  let η : ℚ := min (x.1 - a) (min δ (1 / ((j + 1 : ℕ) : ℚ)))
  have hη_pos : 0 < η := lt_min (sub_pos.mpr x.2) (lt_min hδ_pos (by positivity))
  let y : ℚ := a + η / 2
  have hay : a < y := by dsimp only [y]; linarith
  have hy_lt : y < a + η := by dsimp only [y]; linarith
  have hy_lt_x : y < x.1 := by
    have h1 : η ≤ x.1 - a := min_le_left _ _
    linarith
  have hy_lt_δ : y < a + δ := by
    have h1 : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hy_lt_inv : y < a + 1 / ((j + 1 : ℕ) : ℚ) := by
    have h1 : η ≤ 1 / ((j + 1 : ℕ) : ℚ) := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hΘ : Θ y < Θ x.1 := by
    have hlt := (abs_lt.mp (hδ y hay hy_lt_δ)).2
    linarith
  exact ⟨⟨y, hay⟩, hy_lt_x, hy_lt_inv, hΘ⟩

lemma exists_strictAnti_seq_of_rightCont {Θ : ℚ → ℝ} {a : ℚ}
    (hrc : ∀ ε > 0, ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, a < q → q < a + δ → |Θ q - Θ a| < ε)
    (hgt : ∀ q : ℚ, a < q → Θ a < Θ q) :
    ∃ r : ℕ → ℚ, StrictAnti r ∧ (∀ j, a < r j) ∧
      Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop (nhds (a : ℝ)) ∧
      StrictAnti (fun j => Θ (r j)) := by
  let next : ℕ → {q : ℚ // a < q} → {q : ℚ // a < q} :=
    fun j x => Classical.choose (step_of_rightCont hrc hgt j x)
  have hnext : ∀ j x,
      (next j x).1 < x.1 ∧ (next j x).1 < a + 1 / ((j + 1 : ℕ) : ℚ) ∧ Θ (next j x).1 < Θ x.1 :=
    fun j x => Classical.choose_spec (step_of_rightCont hrc hgt j x)
  let seq : ℕ → {q : ℚ // a < q} := Nat.rec ⟨a + 1, by linarith⟩ next
  let r : ℕ → ℚ := fun j => (seq j).1
  have hstep : ∀ j, r (j + 1) < r j ∧ r (j + 1) < a + 1 / ((j + 1 : ℕ) : ℚ) ∧
      Θ (r (j + 1)) < Θ (r j) := fun j => hnext j (seq j)
  refine ⟨r, strictAnti_nat_of_succ_lt (fun j => (hstep j).1), fun j => (seq j).2, ?_,
    strictAnti_nat_of_succ_lt (fun j => (hstep j).2.2)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 1, fun j hj => ?_⟩
  have hgt_r : (a : ℝ) < (r j : ℝ) := by exact_mod_cast (seq j).2
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt_r)]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hlt_q : r (m + 1) < a + 1 / ((m + 1 : ℕ) : ℚ) := (hstep m).2.1
  have hlt_r : (r (m + 1) : ℝ) < (a : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
    have h1 : ((r (m + 1) : ℚ) : ℝ) < ((a + 1 / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hlt_q
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h1
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm_gt : 1 / ε < ((m + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ m + 1))
  have hinv : 1 / ((m + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : 1 < ((m + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
    linarith
  linarith

end StrictSeqProof

open StrictSeqProof

/-- **Corollary 3.6, decreasing sequence**: given right-continuity of `q ↦ Θ(E_q)` on `ℚ_{≥ 2}`,
for every integer `k ≥ 2` and for `5 / 2` there exists a strictly decreasing rational sequence
`r_j ↘ a / b` along which `Θ(E_{r_j})` is strictly decreasing. -/
theorem cor_strict_seq : stmt_cor_strict_seq := by
  intro Θ hΘ hrc
  have hStr : stmt_cor_strict_attained :=
    cor_strict_attained_of
      (thm_finite_power_of lem_bracelet_lift lem_torus_emb)
      (thm_zhu_main_of lem_kary_link lem_kary_down)
  constructor
  · intro k hk
    have hk_q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hΘk : Θ (k : ℚ) = (k : ℝ) := by
      rw [hΘ (k : ℚ) hk_q]
      have hnum : ((k : ℚ)).num.toNat = k := by simp
      have hden : ((k : ℚ)).den = 1 := by simp
      rw [hnum, hden]
      exact shannonCap_fracGraph_int hk
    have hgt : ∀ q : ℚ, (k : ℚ) < q → Θ (k : ℚ) < Θ q := by
      intro q hkq
      have hq2 : (2 : ℚ) ≤ q := hk_q.trans hkq.le
      rw [hΘk, hΘ q hq2]
      obtain ⟨hp, hq_pos, hcast⟩ := rat_ge_two_num_den hq2
      have hlt_r : (k : ℝ) < (q.num.toNat : ℝ) / (q.den : ℝ) := by
        rw [← hcast]; exact_mod_cast hkq
      exact hStr.2.1 k q.num.toNat q.den hk hp hq_pos hlt_r
    have hres := exists_strictAnti_seq_of_rightCont (hrc (k : ℚ) hk_q) hgt
    simpa only [Rat.cast_natCast] using hres
  · have h52_q : (2 : ℚ) ≤ (5 : ℚ) / 2 := by norm_num
    have hΘ52 : Θ ((5 : ℚ) / 2) = Real.sqrt 5 := by
      rw [hΘ ((5 : ℚ) / 2) h52_q]
      have hnum : ((5 : ℚ) / 2).num.toNat = 5 := by norm_num
      have hden : ((5 : ℚ) / 2).den = 2 := by norm_num
      rw [hnum, hden]
      exact shannonCap_fracGraph_5_2
    have hgt : ∀ q : ℚ, (5 : ℚ) / 2 < q → Θ ((5 : ℚ) / 2) < Θ q := by
      intro q h5q
      have hq2 : (2 : ℚ) ≤ q := h52_q.trans h5q.le
      rw [hΘ52, hΘ q hq2]
      obtain ⟨hp, hq_pos, hcast⟩ := rat_ge_two_num_den hq2
      have hlt_r : (5 : ℝ) / 2 < (q.num.toNat : ℝ) / (q.den : ℝ) := by
        rw [← hcast]
        have h1 : (((5 : ℚ) / 2 : ℚ) : ℝ) < (q : ℝ) := Rat.cast_lt.mpr h5q
        simpa only [Rat.cast_div, Rat.cast_ofNat] using h1
      exact hStr.2.2 q.num.toNat q.den hp hq_pos hlt_r
    have hres := exists_strictAnti_seq_of_rightCont (hrc ((5 : ℚ) / 2) h52_q) hgt
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hres

end GoodBox
