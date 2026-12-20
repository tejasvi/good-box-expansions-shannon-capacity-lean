import GoodBox.Spec

/-!
# Lemmas 4.2 and 4.3: linking `k`-good boxes to fraction graphs and downward closure

This file proves:
- `GoodBox.lem_kary_link` (Lemma 4.2): a `k`-good box `B_k(n_0, …, n_{d-1})` yields an independent
  set of size `k^d + 1` in `⊠_i E_{(k n_i + 1) / n_i}` via `ι_n(x) = (-n * x) mod (k * n + 1)`.
- `GoodBox.lem_kary_down` (Lemma 4.3): downward closure of `k`-good boxes.
- Reusable `indepNum` and `shannonCap` upper-bound / `le_csSup` helpers for finite graphs.
-/

namespace GoodBox
namespace KaryProof

/-! ### 1. Finite-graph `indepNum` and `shannonCap` helpers -/

lemma bddAbove_indepSet_cards {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V)} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨S, rfl, _⟩
  exact Finset.card_le_univ S

lemma le_indepNum_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : S.card ≤ indepNum G :=
  le_csSup (bddAbove_indepSet_cards G) ⟨S, rfl, hS⟩

lemma indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    indepNum G ≤ Fintype.card V := by
  refine csSup_le ⟨0, ∅, rfl, by simp⟩ ?_
  rintro n ⟨S, rfl, _⟩
  exact Finset.card_le_univ S

lemma bddAbove_shannonCap_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {r : ℝ | ∃ d : ℕ, 1 ≤ d ∧ r = ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro r ⟨d, hd, rfl⟩
  have hcard : indepNum (strongPow G d) ≤ (Fintype.card V) ^ d := by
    have h1 := indepNum_le_card (strongPow G d)
    simpa [Fintype.card_pi] using h1
  have hcardR : (indepNum (strongPow G d) : ℝ) ≤ (Fintype.card V : ℝ) ^ d := by
    exact_mod_cast hcard
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  calc ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
      ≤ ((Fintype.card V : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcardR (by positivity)
    _ = (Fintype.card V : ℝ) ^ ((d : ℝ) * ((1 : ℝ) / (d : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    _ = (Fintype.card V : ℝ) := by
        rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]

lemma le_shannonCap_of_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (indepNum (strongPow G d) : ℝ)) :
    c ^ ((1 : ℝ) / (d : ℝ)) ≤ shannonCap G := by
  have h1 : c ^ ((1 : ℝ) / (d : ℝ)) ≤ ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow hc0 hc (by positivity)
  exact h1.trans (le_csSup (bddAbove_shannonCap_set G) ⟨d, hd, rfl⟩)

/-! ### 2. Basic properties of `kSim1` and `k`-skeletons -/

lemma kSim1_symm {k x y : ℕ} (h : kSim1 k x y) : kSim1 k y x := by
  unfold kSim1 at h ⊢
  rw [max_comm, min_comm]
  exact h.imp Eq.symm id

lemma kSim_symm {k d : ℕ} {x y : Fin d → ℕ} (h : kSim k x y) : kSim k y x := by
  rcases h with rfl | ⟨i, hne, hsim⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, hne.symm, kSim1_symm hsim⟩

lemma kSim1_of_sub_range {k a b : ℕ} (hk : 2 ≤ k) (hba : b < a)
    (hle : a - b ≤ k - 1) : kSim1 k a b := by
  refine Or.inr ?_
  have hmax : max a b = a := max_eq_left hba.le
  have hmin : min a b = b := min_eq_right hba.le
  simp only [hmax, hmin]
  by_cases h1 : a - b = 1
  · exact Or.inl h1
  · right
    have hlt : a - b < k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

lemma not_kSim1_of_mod_eq {k x y : ℕ} (hk : 2 ≤ k) (hne : x ≠ y) (hmod : x % k = y % k) :
    ¬ kSim1 k x y := by
  intro hsim
  rcases hsim with rfl | hsep
  · exact hne rfl
  · set a := max x y
    set b := min x y
    have hlt : b < a := by
      rcases lt_or_gt_of_ne hne with h | h
      · simp [a, b, max_eq_right h.le, min_eq_left h.le, h]
      · simp [a, b, max_eq_left h.le, min_eq_right h.le, h]
    have hmod_ab : a % k = b % k := by
      rcases le_total x y with h | h
      · simp [a, b, max_eq_right h, min_eq_left h, hmod]
      · simp [a, b, max_eq_left h, min_eq_right h, hmod]
    have hdiv : k ∣ a - b := by
      have h1 : a - b + b = a := Nat.sub_add_cancel hlt.le
      have h2 : (a - b) % k = 0 := by
        have h3 := congrArg (· % k) h1
        rw [Nat.add_mod, hmod_ab] at h3
        have hlt1 : (a - b) % k < k := Nat.mod_lt _ (by omega)
        have hlt2 : b % k < k := Nat.mod_lt _ (by omega)
        by_contra hnz
        have hsum : (a - b) % k + b % k ≠ b % k := by omega
        by_cases hge : k ≤ (a - b) % k + b % k
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h3; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
      exact Nat.dvd_of_mod_eq_zero h2
    have hmod0 : (a - b) % k = 0 := Nat.mod_eq_zero_of_dvd hdiv
    rcases hsep with h1 | ⟨h2, _⟩
    · rw [h1] at hdiv
      exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdiv) (by omega)
    · omega

/-! ### 3. Lemma 4.2 (`lem_kary_link`) -/

/-- The bijection `ι_n(x) = (-n * x) mod (k * n + 1)`. -/
def karyIota (k n x : ℕ) : ZMod (k * n + 1) :=
  -((n : ZMod (k * n + 1)) * (x : ZMod (k * n + 1)))

lemma mul_karyIota (k n x : ℕ) :
    (k : ZMod (k * n + 1)) * karyIota k n x = (x : ZMod (k * n + 1)) := by
  unfold karyIota
  have hkn : ((k * n : ℕ) : ZMod (k * n + 1)) = -1 := by
    have h1 : ((k * n + 1 : ℕ) : ZMod (k * n + 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  calc (k : ZMod (k * n + 1)) * -((n : ZMod (k * n + 1)) * (x : ZMod (k * n + 1)))
      = -(((k * n : ℕ) : ZMod (k * n + 1))) * (x : ZMod (k * n + 1)) := by push_cast; ring
    _ = -(-1) * (x : ZMod (k * n + 1)) := by rw [hkn]
    _ = (x : ZMod (k * n + 1)) := by ring

lemma karyIota_inj_on {k n x y : ℕ} (hx : x ≤ k * n) (hy : y ≤ k * n)
    (heq : karyIota k n x = karyIota k n y) : x = y := by
  have : NeZero (k * n + 1) := ⟨Nat.succ_ne_zero _⟩
  have h1 : (x : ZMod (k * n + 1)) = (y : ZMod (k * n + 1)) := by
    rw [← mul_karyIota k n x, ← mul_karyIota k n y, heq]
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2

lemma circDist_karyIota_zero_ge {k n z : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hz : z ∈ kBdry1 k n) : n ≤ circDist (k * n + 1) (karyIota k n z) 0 := by
  have : NeZero (k * n + 1) := ⟨Nat.succ_ne_zero _⟩
  rcases hz with ⟨hz1, hzn, hcases⟩
  set p := k * n + 1
  have hkn : ((k * n : ℕ) : ZMod p) = -1 := by
    have h1 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    simp only [p] at h1; rw [Nat.cast_add, Nat.cast_one] at h1; exact eq_neg_of_add_eq_zero_left h1
  have hval_neg : ∀ u : ℕ, 1 ≤ u → u < p → (-(u : ZMod p)).val = p - u := by
    intro u hu1 hup
    have h1 : -(u : ZMod p) = ((p - u : ℕ) : ZMod p) := by
      have hsum : ((u : ℕ) : ZMod p) + ((p - u : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hup.le]; exact ZMod.natCast_self p
      exact eq_of_sub_eq_zero (by linear_combination -hsum)
    rw [h1, ZMod.val_natCast_of_lt (by omega)]
  have hcirc_of_eq : ∀ u : ℕ, 1 ≤ u → u < p → karyIota k n z = (u : ZMod p) →
      n ≤ u → n ≤ p - u → n ≤ circDist p (karyIota k n z) 0 := by
    intro u hu1 hup heq h1 h2
    unfold circDist
    rw [sub_zero, zero_sub, heq, ZMod.val_natCast_of_lt hup, hval_neg u hu1 hup]
    exact le_min h1 h2
  rcases hcases with rfl | rfl | ⟨hr2, hrk⟩
  · -- `z = 1`: `ι_n(1) = -n = (k-1)*n + 1`
    have heq : karyIota k n 1 = (((k - 1) * n + 1 : ℕ) : ZMod p) := by
      unfold karyIota
      have h1 : ((k - 1) * n + 1) + n = p := by
        have : (k - 1) * n + n = k * n := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      have h2 : ((((k - 1) * n + 1 : ℕ) : ZMod p)) + (n : ZMod p) = 0 := by
        rw [← Nat.cast_add, h1]; exact ZMod.natCast_self p
      linear_combination -h2
    have h1 : n ≤ (k - 1) * n := Nat.le_mul_of_pos_left n (by omega)
    exact hcirc_of_eq ((k - 1) * n + 1) (by omega) (by
      have : (k - 1) * n + n = k * n := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega) heq (by omega) (by
      have : (k - 1) * n + n = k * n := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega)
  · -- `z = k * n`: `ι_n(k * n) = n`
    have heq : karyIota k n (k * n) = (n : ZMod p) := by
      unfold karyIota
      rw [hkn]; ring
    have h2 : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk
    exact hcirc_of_eq n hn (by omega) heq le_rfl (by omega)
  · -- `2 ≤ z % k ≤ k - 1`: `z = k * q + r`, `ι_n(z) = (k - r) * n + 1 + q`
    set q := z / k
    set r := z % k
    have hqr : k * q + r = z := Nat.div_add_mod z k
    have hqn : q < n := by
      by_contra hge
      have h1 : k * n ≤ k * q := Nat.mul_le_mul_left k (not_lt.mp hge)
      omega
    set u := (k - r) * n + 1 + q
    have hu_eq : karyIota k n z = (u : ZMod p) := by
      have hmul : (k : ZMod p) * (u : ZMod p) = (z : ZMod p) := by
        have hnat : k * u = (k - r) * p + z := by
          have h1 : k * ((k - r) * n) = (k - r) * (k * n) := by ring
          have h2 : (k - r) + r = k := Nat.sub_add_cancel (by omega)
          have h3 : (k - r) * p = (k - r) * (k * n) + (k - r) := by simp only [p]; ring
          have h4 : k * u = k * ((k - r) * n) + k + k * q := by simp only [u]; ring
          omega
        have hcast : ((k * u : ℕ) : ZMod p) = (((k - r) * p + z : ℕ) : ZMod p) := by rw [hnat]
        push_cast at hcast
        simpa [ZMod.natCast_self] using hcast
      have h2 := mul_karyIota k n z
      have h3 : (k : ZMod p) * (karyIota k n z - (u : ZMod p)) = 0 := by
        rw [mul_sub, h2, hmul, sub_self]
      have h4 : (-(n : ZMod p)) * ((k : ZMod p) * (karyIota k n z - (u : ZMod p))) = 0 := by
        rw [h3, mul_zero]
      have h5 : (-(n : ZMod p)) * (k : ZMod p) = 1 := by
        have : -(((k * n : ℕ) : ZMod p)) = 1 := by rw [hkn]; ring
        push_cast at this; linear_combination this
      rw [← mul_assoc, h5, one_mul] at h4
      exact sub_eq_zero.mp h4
    have hlo : n ≤ (k - r) * n := Nat.le_mul_of_pos_left n (by omega)
    have hhi : (k - r) * n + n ≤ (k - 1) * n := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right n (by omega)
    have hkn_split : (k - 1) * n + n = k * n := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have hu_1 : 1 ≤ u := Nat.le_trans (Nat.le_add_left 1 ((k - r) * n)) (Nat.le_add_right _ q)
    have hu_n : n ≤ u := hlo.trans (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ q))
    have hu_le : u ≤ (k - 1) * n := by
      calc u = (k - r) * n + (q + 1) := by dsimp only [u]; ring
        _ ≤ (k - r) * n + n := Nat.add_le_add_left hqn _
        _ ≤ (k - 1) * n := hhi
    have hu_lt : u < p := Nat.lt_of_le_of_lt hu_le (by dsimp only [p]; omega)
    have hu_hi : n ≤ p - u := by dsimp only [p]; omega
    exact hcirc_of_eq u hu_1 hu_lt hu_eq hu_n hu_hi

lemma circDist_karyIota_ge_of_kSim1 {k n a b : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a) (han : a ≤ k * n) (hb1 : 1 ≤ b) (hbn : b ≤ k * n)
    (hne : a ≠ b) (hsim : kSim1 k a b) :
    n ≤ circDist (k * n + 1) (karyIota k n a) (karyIota k n b) := by
  have hsub : ∀ x y : ℕ, y < x → x ≤ k * n →
      circDist (k * n + 1) (karyIota k n x) (karyIota k n y) =
        circDist (k * n + 1) (karyIota k n (x - y)) 0 := by
    intro x y hyx _
    have hdiff : karyIota k n x - karyIota k n y = karyIota k n (x - y) := by
      unfold karyIota
      rw [Nat.cast_sub hyx.le]; ring
    unfold circDist
    rw [hdiff, sub_zero, zero_sub, ← neg_sub, hdiff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsym : circDist (k * n + 1) (karyIota k n a) (karyIota k n b) =
        circDist (k * n + 1) (karyIota k n b) (karyIota k n a) := by
      unfold circDist; exact min_comm _ _
    rw [hsym, hsub b a hlt hbn]
    have hmem : b - a ∈ kBdry1 k n := by
      rcases hsim with rfl | hsep
      · exact absurd rfl hne
      · simp only [max_eq_right hlt.le, min_eq_left hlt.le] at hsep
        refine ⟨by omega, by omega, ?_⟩
        rcases hsep with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
    exact circDist_karyIota_zero_ge hk hn hmem
  · rw [hsub a b hgt han]
    have hmem : a - b ∈ kBdry1 k n := by
      rcases hsim with rfl | hsep
      · exact absurd rfl hne
      · simp only [max_eq_left hgt.le, min_eq_right hgt.le] at hsep
        refine ⟨by omega, by omega, ?_⟩
        rcases hsep with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
    exact circDist_karyIota_zero_ge hk hn hmem

/-! ### 4. Lemma 4.3 (`lem_kary_down`): single-coordinate reduction -/

/-- One-step downward-closure map `τ : [kn] → [k(n - 1)]`. -/
def downMap (k n x : ℕ) : ℕ :=
  if x ≤ k * (n - 1) then x else x - k

lemma downMap_bounds {k n x : ℕ} (hn : 2 ≤ n) (hx1 : 1 ≤ x) (hxn : x ≤ k * n) :
    1 ≤ downMap k n x ∧ downMap k n x ≤ k * (n - 1) := by
  have hkn : k * (n - 1) + k = k * n := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  unfold downMap
  split_ifs with h
  · exact ⟨hx1, h⟩
  · have h1 : k ≤ k * (n - 1) := Nat.le_mul_of_pos_right k (by omega)
    omega

lemma downMap_mod {k n x : ℕ} (hn : 2 ≤ n) : downMap k n x % k = x % k := by
  unfold downMap
  split_ifs with h
  · rfl
  · have h1 : k ≤ k * (n - 1) := Nat.le_mul_of_pos_right k (by omega)
    have h2 : k ≤ x := by omega
    conv_rhs => rw [← Nat.sub_add_cancel h2]
    rw [Nat.add_mod_right]

lemma downMap_bdry {k n x : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hx : x ∈ kBdry1 k n) :
    downMap k n x ∈ kBdry1 k (n - 1) := by
  rcases hx with ⟨hx1, hxn, hcases⟩
  obtain ⟨h1, h2⟩ := downMap_bounds hn hx1 hxn
  refine ⟨h1, h2, ?_⟩
  have hkn : k * (n - 1) + k = k * n := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have hge : k ≤ k * (n - 1) := Nat.le_mul_of_pos_right k (by omega)
  rcases hcases with rfl | rfl | hmod
  · left; unfold downMap; split_ifs <;> omega
  · right; left; unfold downMap; split_ifs <;> omega
  · right; right; rw [downMap_mod hn]; exact hmod

lemma downMap_kSim1 {k n a b : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (ha1 : 1 ≤ a) (han : a ≤ k * n) (hb1 : 1 ≤ b) (hbn : b ≤ k * n)
    (hne : a ≠ b) (hsim : kSim1 k a b) :
    downMap k n a ≠ downMap k n b ∧ kSim1 k (downMap k n a) (downMap k n b) := by
  have hord : ∀ x y : ℕ, 1 ≤ y → y < x → x ≤ k * n → kSim1 k x y →
      downMap k n x ≠ downMap k n y ∧ kSim1 k (downMap k n x) (downMap k n y) := by
    intro x y hy1 hyx hxn hxy
    have hkn : k * (n - 1) + k = k * n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have hge : k ≤ k * (n - 1) := Nat.le_mul_of_pos_right k (by omega)
    by_cases hx : x ≤ k * (n - 1)
    · have hy : y ≤ k * (n - 1) := hyx.le.trans hx
      simp only [downMap, hx, hy, ↓reduceIte]
      exact ⟨hyx.ne', hxy⟩
    · by_cases hy : y ≤ k * (n - 1)
      · simp only [downMap, hx, hy, ↓reduceIte]
        rcases hxy with h0 | hsep
        · exact absurd h0 hyx.ne'
        · simp only [max_eq_left hyx.le, min_eq_right hyx.le] at hsep
          rcases hsep with h1 | ⟨hr2, hrk⟩
          · have hlt : x - k < y := by omega
            have hsub : y - (x - k) = k - 1 := by omega
            exact ⟨hlt.ne, kSim1_symm (kSim1_of_sub_range hk hlt (by omega))⟩
          · set q := (x - y) / k
            set r := (x - y) % k
            have hqr : k * q + r = x - y := Nat.div_add_mod (x - y) k
            by_cases hq : 1 ≤ q
            · have hlt : y < x - k := by
                have : k * 1 ≤ k * q := Nat.mul_le_mul_left k hq
                omega
              refine ⟨hlt.ne', Or.inr ?_⟩
              simp only [max_eq_left hlt.le, min_eq_right hlt.le]
              right
              have hsub : x - k - y = k * (q - 1) + r := by
                have : k * (q - 1) + k = k * q := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
                omega
              rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              exact ⟨hr2, hrk⟩
            · have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hpos => hq hpos)
              have hlt : x - k < y := by rw [hq0, mul_zero, zero_add] at hqr; omega
              have hsub : y - (x - k) ≤ k - 1 := by rw [hq0, mul_zero, zero_add] at hqr; omega
              exact ⟨hlt.ne, kSim1_symm (kSim1_of_sub_range hk hlt hsub)⟩
      · simp only [downMap, hx, hy, ↓reduceIte]
        have hlt : y - k < x - k := by omega
        refine ⟨hlt.ne', ?_⟩
        rcases hxy with h0 | hsep
        · exact absurd h0 hyx.ne'
        · simp only [max_eq_left hyx.le, min_eq_right hyx.le] at hsep
          refine Or.inr ?_
          simp only [max_eq_left hlt.le, min_eq_right hlt.le]
          have hsub : x - k - (y - k) = x - y := by omega
          rwa [hsub]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h2⟩ := hord b a ha1 hlt hbn (kSim1_symm hsim)
    exact ⟨h1.symm, kSim1_symm h2⟩
  · exact hord a b hb1 hgt han hsim

lemma kary_down_step {k d : ℕ} (ns : Fin d → ℕ) (i₀ : Fin d) (hk : 2 ≤ k)
    (hi₀ : 2 ≤ ns i₀) (hgood : IsKGoodBox k ns) :
    IsKGoodBox k (Function.update ns i₀ (ns i₀ - 1)) := by
  classical
  rcases hgood with ⟨S, hScard, hSbdry, hSsim⟩
  let f : (Fin d → ℕ) → (Fin d → ℕ) := fun x => Function.update x i₀ (downMap k (ns i₀) (x i₀))
  have hf_inj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hne
    rcases hSsim x hx y hy with rfl | ⟨i, hxi, hsimi⟩
    · exact hne rfl
    · have hmod : x i % k = y i % k := by
        have heq := congrFun hxy i
        by_cases hi : i = i₀
        · subst hi
          simp only [f, Function.update_self] at heq
          have := congrArg (· % k) heq
          rwa [downMap_mod hi₀, downMap_mod hi₀] at this
        · simp only [f, Function.update_of_ne hi] at heq
          rw [heq]
      exact not_kSim1_of_mod_eq hk hxi hmod hsimi
  refine ⟨S.image f, by rw [Finset.card_image_of_injOn hf_inj, hScard], ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases hSbdry x hx with ⟨hxbox, i, hxi⟩
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i₀
      · subst hj; simp only [f, Function.update_self]
        exact downMap_bounds hi₀ (hxbox j).1 (hxbox j).2
      · simp only [f, Function.update_of_ne hj]; exact hxbox j
    · refine ⟨i, ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp only [f, Function.update_self]; exact downMap_bdry hk hi₀ hxi
      · simp only [f, Function.update_of_ne hi]; exact hxi
  · intro y₁ hy₁ y₂ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    rcases hSsim x₁ hx₁ x₂ hx₂ with rfl | ⟨i, hne, hsim⟩
    · exact Or.inl rfl
    · right
      refine ⟨i, ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp only [f, Function.update_self]
        exact downMap_kSim1 hk hi₀ ((hSbdry x₁ hx₁).1 i).1 ((hSbdry x₁ hx₁).1 i).2
          ((hSbdry x₂ hx₂).1 i).1 ((hSbdry x₂ hx₂).1 i).2 hne hsim
      · simp only [f, Function.update_of_ne hi]; exact ⟨hne, hsim⟩

end KaryProof

open KaryProof

/-- **Lemma 4.2** (`lem:kary-link`): a `k`-good box `B_k(n_0, …, n_{d-1})` yields an independent
set of size `k^d + 1` in the strong product `⊠_i E_{(k n_i + 1) / n_i}`. -/
theorem lem_kary_link : stmt_lem_kary_link := by
  intro k d ns hk hns hgood
  classical
  have : ∀ i : Fin d, NeZero (k * ns i + 1) := fun _ => ⟨Nat.succ_ne_zero _⟩
  rcases hgood with ⟨S, hScard, hSbdry, hSsim⟩
  let F : (Fin d → ℕ) → (∀ i : Fin d, ZMod (k * ns i + 1)) :=
    fun x i => karyIota k (ns i) (x i)
  have hF_inj : Set.InjOn F S := by
    intro x hx y hy hxy
    ext i
    exact karyIota_inj_on ((hSbdry x hx).1 i).2 ((hSbdry y hy).1 i).2 (congrFun hxy i)
  have h0_nmem : (0 : ∀ i : Fin d, ZMod (k * ns i + 1)) ∉ S.image F := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hx0⟩
    rcases (hSbdry x hx).2 with ⟨i, hxi⟩
    have heq : karyIota k (ns i) (x i) = karyIota k (ns i) 0 := by
      have h1 := congrFun hx0 i
      simpa [F, karyIota] using h1
    have h0 := karyIota_inj_on hxi.2.1 (Nat.zero_le _) heq
    exact absurd h0 (by have := hxi.1; omega)
  let T : Finset (∀ i : Fin d, ZMod (k * ns i + 1)) := insert 0 (S.image F)
  have hTcard : T.card = k ^ d + 1 := by
    rw [Finset.card_insert_of_notMem h0_nmem, Finset.card_image_of_injOn hF_inj, hScard]
  have hTind : (strongProdFam (fun i : Fin d => fracGraph (k * ns i + 1) (ns i))).IsIndepSet
      (T : Set _) := by
    intro u hu v hv huv hadj
    have hu' : u = 0 ∨ ∃ x ∈ S, F x = u := by
      simpa [T, Finset.mem_insert, Finset.mem_image] using hu
    have hv' : v = 0 ∨ ∃ y ∈ S, F y = v := by
      simpa [T, Finset.mem_insert, Finset.mem_image] using hv
    have hnot_zero : ∀ x ∈ S,
        ¬ (strongProdFam (fun i : Fin d => fracGraph (k * ns i + 1) (ns i))).Adj (F x) 0 := by
      intro x hx ⟨_, hall⟩
      rcases (hSbdry x hx).2 with ⟨i, hxi⟩
      have hdist := circDist_karyIota_zero_ge hk (hns i) hxi
      rcases hall i with heq | ⟨_, hlt⟩
      · have h0 := karyIota_inj_on hxi.2.1 (Nat.zero_le _)
          (by simpa [F, karyIota] using heq)
        exact absurd h0 (by have := hxi.1; omega)
      · exact not_lt_of_ge hdist hlt
    rcases hu' with rfl | ⟨x, hx, rfl⟩
    · rcases hv' with rfl | ⟨y, hy, rfl⟩
      · exact huv rfl
      · exact hnot_zero y hy hadj.symm
    · rcases hv' with rfl | ⟨y, hy, rfl⟩
      · exact hnot_zero x hx hadj
      · have hxy : x ≠ y := fun h => huv (by rw [h])
        rcases hSsim x hx y hy with rfl | ⟨i, hne, hsim⟩
        · exact hxy rfl
        · have hdist := circDist_karyIota_ge_of_kSim1 hk (hns i)
            ((hSbdry x hx).1 i).1 ((hSbdry x hx).1 i).2
            ((hSbdry y hy).1 i).1 ((hSbdry y hy).1 i).2 hne hsim
          rcases hadj.2 i with heq | ⟨_, hlt⟩
          · exact hne (karyIota_inj_on ((hSbdry x hx).1 i).2 ((hSbdry y hy).1 i).2 heq)
          · exact not_lt_of_ge hdist hlt
  rw [← hTcard]
  exact le_indepNum_of_isIndepSet hTind

/-- **Lemma 4.3** (`lem:kary-down`): downward closure of `k`-good boxes. -/
theorem lem_kary_down : stmt_lem_kary_down := by
  intro k d ns ms hk hms hgood
  suffices ∀ s : ℕ, ∀ ns' : Fin d → ℕ, (∀ i, 1 ≤ ms i ∧ ms i ≤ ns' i) →
      (∑ i : Fin d, (ns' i - ms i)) = s → IsKGoodBox k ns' → IsKGoodBox k ms from
    this (∑ i : Fin d, (ns i - ms i)) ns hms rfl hgood
  intro s
  induction s with
  | zero =>
    intro ns' hms' hsum hgood'
    have heq : ns' = ms := by
      ext i
      have h0 : ns' i - ms i = 0 :=
        Nat.eq_zero_of_le_zero (by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun j => ns' j - ms j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hle := (hms' i).2
      omega
    rwa [← heq]
  | succ s ih =>
    intro ns' hms' hsum hgood'
    have hex : ∃ i₀ : Fin d, ms i₀ < ns' i₀ := by
      by_contra h
      have h0 : ∀ i : Fin d, ns' i - ms i = 0 := fun i => by
        have hle : ns' i ≤ ms i := not_lt.mp fun hlt => h ⟨i, hlt⟩
        omega
      have : ∑ i : Fin d, (ns' i - ms i) = 0 := Finset.sum_eq_zero fun i _ => h0 i
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀2 : 2 ≤ ns' i₀ := by have := (hms' i₀).1; omega
    let ns'' := Function.update ns' i₀ (ns' i₀ - 1)
    have hms'' : ∀ i, 1 ≤ ms i ∧ ms i ≤ ns'' i := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp only [ns'', Function.update_self]; exact ⟨(hms' i).1, by omega⟩
      · simp only [ns'', Function.update_of_ne hi]; exact hms' i
    have hsum'' : ∑ i : Fin d, (ns'' i - ms i) = s := by
      have hdiff : ∑ i : Fin d, (ns'' i - ms i) + 1 = ∑ i : Fin d, (ns' i - ms i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (ns'' i - ms i) =
            ∑ i ∈ Finset.univ.erase i₀, (ns' i - ms i) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [ns'', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest]
        simp only [ns'', Function.update_self]
        omega
      omega
    exact ih ns'' hms'' hsum'' (kary_down_step ns' i₀ hk hi₀2 hgood')

end GoodBox
