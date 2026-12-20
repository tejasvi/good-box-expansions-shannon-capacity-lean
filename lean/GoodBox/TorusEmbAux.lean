import GoodBox.BraceletLift

/-!
# Auxiliary lemmas for Lemma 3.4 (bracelet edges, `Circle` lifts, and `circDist` on `ZMod`)

This file collects the reusable helpers for `GoodBox/TorusEmb.lean` and `GoodBox/C5Line.lean`:
- `bracelet_adj_dichotomy`: exact symmetric case split of edges in `braceletGraph M n`.
- `circle_exists_centered_lift` and `circle_dist_coe_zero_eq_abs` on `Circle = AddCircle (1 : ℝ)`.
- `circDist` properties on `ZMod`: symmetry, translation invariance, triangle inequality,
  exact scaling `circDist_scale`, integer bound `circDist_int_le_natAbs`, and quotient
  cohomomorphism `circDist_div_lt_imp`.
-/

namespace GoodBox
namespace BraceletProof

/-! ### 1. Bracelet edge classification and `Circle` helpers -/

/-- Clean symmetric case split of `(braceletGraph M n).Adj u w`: every edge falls into one of
five concrete pairs (or their reversals). -/
lemma bracelet_adj_dichotomy {M n : ℕ} (hn : 1 ≤ n) {u w : BraceletVert M n}
    (h : (braceletGraph M n).Adj u w) :
    (∃ l : Fin (M - 1), (u = .root ∧ w = .odd ⟨0, hn⟩ l) ∨ (w = .root ∧ u = .odd ⟨0, hn⟩ l)) ∨
    ((u = .root ∧ w = .even ⟨n - 1, by omega⟩) ∨ (w = .root ∧ u = .even ⟨n - 1, by omega⟩)) ∨
    (∃ (t : Fin n) (l₁ l₂ : Fin (M - 1)), l₁ ≠ l₂ ∧ u = .odd t l₁ ∧ w = .odd t l₂) ∨
    (∃ (t₁ t₂ : Fin n) (l : Fin (M - 1)), t₂.1 = t₁.1 + 1 ∧
      ((u = .even t₁ ∧ w = .odd t₂ l) ∨ (w = .even t₁ ∧ u = .odd t₂ l))) ∨
    (∃ (t : Fin n) (l : Fin (M - 1)),
      (u = .odd t l ∧ w = .even t) ∨ (w = .odd t l ∧ u = .even t)) := by
  rcases h with ⟨hne, h1 | h2 | ⟨hu, hv, hdiff | hsame⟩⟩
  · rcases h1 with ⟨rfl, hpos⟩
    cases w with
    | root => exact absurd rfl hne
    | even t =>
      simp only [braceletPos] at hpos
      have ht : t = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      subst ht; exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    | odd t l =>
      simp only [braceletPos] at hpos
      have ht : t = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      subst ht; exact Or.inl ⟨l, Or.inl ⟨rfl, rfl⟩⟩
  · rcases h2 with ⟨rfl, hpos⟩
    cases u with
    | root => exact absurd rfl hne
    | even t =>
      simp only [braceletPos] at hpos
      have ht : t = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      subst ht; exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
    | odd t l =>
      simp only [braceletPos] at hpos
      have ht : t = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      subst ht; exact Or.inl ⟨l, Or.inr ⟨rfl, rfl⟩⟩
  · cases u with
    | root => exact absurd rfl hu
    | even t₁ =>
      cases w with
      | root => exact absurd rfl hv
      | even t₂ => simp only [braceletPos] at hdiff; omega
      | odd t₂ l =>
        simp only [braceletPos] at hdiff
        by_cases hlt : t₂.1 = t₁.1 + 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t₁, t₂, l, hlt, Or.inl ⟨rfl, rfl⟩⟩)))
        · have heq : t₁ = t₂ := Fin.ext (by omega)
          subst heq; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t₁, l, Or.inr ⟨rfl, rfl⟩⟩)))
    | odd t₁ l =>
      cases w with
      | root => exact absurd rfl hv
      | even t₂ =>
        simp only [braceletPos] at hdiff
        by_cases hlt : t₁.1 = t₂.1 + 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t₂, t₁, l, hlt, Or.inr ⟨rfl, rfl⟩⟩)))
        · have heq : t₁ = t₂ := Fin.ext (by omega)
          subst heq; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t₁, l, Or.inl ⟨rfl, rfl⟩⟩)))
      | odd t₂ l₂ => simp only [braceletPos] at hdiff; omega
  · cases u with
    | root => exact absurd rfl hu
    | even t₁ => simp only [braceletPos] at hsame; omega
    | odd t₁ l₁ =>
      cases w with
      | root => exact absurd rfl hv
      | even t₂ => simp only [braceletPos] at hsame; omega
      | odd t₂ l₂ =>
        simp only [braceletPos] at hsame
        have ht : t₁ = t₂ := Fin.ext (by omega)
        subst ht
        have hl : l₁ ≠ l₂ := fun h => hne (by rw [h])
        exact Or.inr (Or.inr (Or.inl ⟨t₁, l₁, l₂, hl, rfl, rfl⟩))

lemma circle_dist_coe_zero_eq_abs {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    dist (δ : Circle) 0 = |δ| := by
  rw [dist_zero_right]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hδ)

lemma circle_exists_centered_lift (z : Circle) :
    ∃ δ : ℝ, (δ : Circle) = z ∧ |δ| ≤ 1 / 2 ∧ dist z 0 = |δ| := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z
  let δ : ℝ := y - (round y : ℝ)
  have hmk : (δ : Circle) = z := by
    show ((y - ((round y : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = z
    rw [QuotientAddGroup.mk_sub, hy]
    have h0 : ((((round y : ℤ) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨round y, by simp⟩
    rw [h0, sub_zero]
  have habs : |δ| ≤ 1 / 2 := abs_sub_round y
  exact ⟨δ, hmk, habs, by rw [← hmk]; exact circle_dist_coe_zero_eq_abs habs⟩

/-! ### 2. `circDist` properties on `ZMod` -/

lemma circDist_comm (p : ℕ) (u v : ZMod p) : circDist p u v = circDist p v u := by
  unfold circDist; exact min_comm _ _

lemma circDist_add_right (p : ℕ) (u v c : ZMod p) :
    circDist p (u + c) (v + c) = circDist p u v := by
  unfold circDist; simp [add_sub_add_right_eq_sub]

lemma circDist_neg_left (p : ℕ) (u : ZMod p) :
    circDist p (-u) 0 = circDist p u 0 := by
  unfold circDist; simp [min_comm]

lemma circDist_sub_eq_zero_right (p : ℕ) (u v : ZMod p) :
    circDist p u v = circDist p (u - v) 0 := by
  have := circDist_add_right p u v (-v)
  simpa [sub_eq_add_neg] using this.symm

lemma val_sub_of_le {p : ℕ} [NeZero p] {u v : ZMod p} (h : v.val ≤ u.val) :
    (u - v).val = u.val - v.val := by
  have h1 : u - v = ((u.val - v.val : ℕ) : ZMod p) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) u.val_lt)]

lemma val_sub_of_lt {p : ℕ} [NeZero p] {u v : ZMod p} (h : u.val < v.val) :
    (u - v).val = p + u.val - v.val := by
  have hv := v.val_lt
  have hu := u.val_lt
  have h1 : u - v = ((p + u.val - v.val : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, ZMod.val_natCast_of_lt (by omega)]

lemma circDist_triangle {p : ℕ} [NeZero p] (u v w : ZMod p) :
    circDist p u w ≤ circDist p u v + circDist p v w := by
  have hsame : ∀ a b : ZMod p, (a + b).val ≤ a.val + b.val := fun a b => by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have hdiff : ∀ a b : ZMod p, circDist p a b ≤ a.val + b.val := fun a b => by
    unfold circDist
    rcases le_total b.val a.val with h | h
    · exact (min_le_left _ _).trans (by rw [val_sub_of_le h]; omega)
    · exact (min_le_right _ _).trans (by rw [val_sub_of_le h]; omega)
  rcases le_total (u - v).val (v - u).val with h1 | h1 <;>
    rcases le_total (v - w).val (w - v).val with h2 | h2
  · have h1' : circDist p u v = (u - v).val := min_eq_left h1
    have h2' : circDist p v w = (v - w).val := min_eq_left h2
    rw [h1', h2']
    exact (min_le_left _ _).trans (by
      have heq : u - w = (u - v) + (v - w) := by ring
      rw [heq]; exact hsame _ _)
  · have h1' : circDist p u v = (u - v).val := min_eq_left h1
    have h2' : circDist p v w = (w - v).val := min_eq_right h2
    rw [h1', h2']
    have heq : circDist p u w = circDist p (u - v) (w - v) := by
      have := circDist_add_right p u w (-v)
      simpa [sub_eq_add_neg] using this.symm
    rw [heq]; exact hdiff (u - v) (w - v)
  · have h1' : circDist p u v = (v - u).val := min_eq_right h1
    have h2' : circDist p v w = (v - w).val := min_eq_left h2
    rw [h1', h2', add_comm]
    have heq : circDist p u w = circDist p (v - w) (v - u) := by
      rw [circDist_sub_eq_zero_right p u w, circDist_sub_eq_zero_right p (v - w) (v - u)]
      have : v - w - (v - u) = u - w := by ring
      rw [this]
    rw [heq]; exact hdiff (v - w) (v - u)
  · have h1' : circDist p u v = (v - u).val := min_eq_right h1
    have h2' : circDist p v w = (w - v).val := min_eq_right h2
    rw [h1', h2', add_comm]
    exact (min_le_right _ _).trans (by
      have heq : w - u = (w - v) + (v - u) := by ring
      rw [heq]; exact hsame _ _)

lemma circDist_scale {a M : ℕ} [NeZero a] (hM : 1 ≤ M) (u v : ZMod a) :
    circDist (a * M) (((u.val * M : ℕ) : ZMod (a * M))) (((v.val * M : ℕ) : ZMod (a * M))) =
      M * circDist a u v := by
  have : NeZero (a * M) := ⟨Nat.mul_ne_zero (NeZero.ne a) (by omega)⟩
  have hhalf : ∀ x y : ZMod a,
      ((((x.val * M : ℕ) : ZMod (a * M)) - ((y.val * M : ℕ) : ZMod (a * M))).val) =
        M * (x - y).val := by
    intro x y
    have hxlt : x.val * M < a * M := Nat.mul_lt_mul_of_pos_right x.val_lt (by omega)
    have hylt : y.val * M < a * M := Nat.mul_lt_mul_of_pos_right y.val_lt (by omega)
    have hxv : (((x.val * M : ℕ) : ZMod (a * M))).val = x.val * M := ZMod.val_natCast_of_lt hxlt
    have hyv : (((y.val * M : ℕ) : ZMod (a * M))).val = y.val * M := ZMod.val_natCast_of_lt hylt
    rcases le_or_gt y.val x.val with h | hlt
    · rw [val_sub_of_le (by rw [hxv, hyv]; exact Nat.mul_le_mul_right M h), hxv, hyv,
        val_sub_of_le h, ← Nat.sub_mul, mul_comm]
    · rw [val_sub_of_lt (by rw [hxv, hyv]; exact Nat.mul_lt_mul_of_pos_right hlt (by omega)),
        hxv, hyv, val_sub_of_lt hlt]
      rw [← Nat.add_mul, ← Nat.sub_mul, mul_comm]
  unfold circDist
  rw [hhalf u v, hhalf v u]
  rcases le_total (u - v).val (v - u).val with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left M h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left M h)]

lemma circDist_int_le_natAbs {P : ℕ} [NeZero P] (z : ℤ) :
    circDist P (z : ZMod P) 0 ≤ z.natAbs := by
  unfold circDist
  rw [sub_zero, zero_sub]
  rcases Int.natAbs_eq z with hz | hz
  · refine (min_le_left _ _).trans ?_
    rw [hz, Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · refine (min_le_right _ _).trans ?_
    have hneg : -z = (z.natAbs : ℤ) := by omega
    rw [← Int.cast_neg, hneg, Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _

/-- Projection `ρ(y) = ⌊y / L⌋ mod p` is a cohomomorphism from `E_{Lp / Lq}` to `E_{p / q}`. -/
lemma circDist_div_lt_imp {L p q : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (y z : ZMod (L * p))
    (h : circDist p (((y.val / L : ℕ) : ZMod p)) (((z.val / L : ℕ) : ZMod p)) < q) :
    circDist (L * p) y z < L * q := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero (L * p) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hhalf : ∀ a b : ZMod (L * p),
      ((((a.val / L : ℕ) : ZMod p) - ((b.val / L : ℕ) : ZMod p)).val) < q →
      circDist (L * p) a b < L * q := by
    intro a b hab
    set a₁ := a.val / L; set a₀ := a.val % L
    set b₁ := b.val / L; set b₀ := b.val % L
    have ha_eq : L * a₁ + a₀ = a.val := Nat.div_add_mod a.val L
    have hb_eq : L * b₁ + b₀ = b.val := Nat.div_add_mod b.val L
    have ha₀ : a₀ < L := Nat.mod_lt _ (by omega)
    have hb₀ : b₀ < L := Nat.mod_lt _ (by omega)
    have ha₁ : a₁ < p := Nat.div_lt_of_lt_mul a.val_lt
    have hb₁ : b₁ < p := Nat.div_lt_of_lt_mul b.val_lt
    have hav : ((a₁ : ZMod p)).val = a₁ := ZMod.val_natCast_of_lt ha₁
    have hbv : ((b₁ : ZMod p)).val = b₁ := ZMod.val_natCast_of_lt hb₁
    rcases le_or_gt b₁ a₁ with hba | hab'
    · rw [val_sub_of_le (by rw [hav, hbv]; exact hba), hav, hbv] at hab
      rcases eq_or_lt_of_le hba with heq | hlt
      · rcases le_total b.val a.val with hle | hle
        · refine (min_le_left _ _).trans_lt ?_
          rw [val_sub_of_le hle]
          have : L * 1 ≤ L * q := Nat.mul_le_mul_left L hq
          rw [← ha_eq, ← hb_eq, heq]; omega
        · refine (min_le_right _ _).trans_lt ?_
          rw [val_sub_of_le hle]
          have : L * 1 ≤ L * q := Nat.mul_le_mul_left L hq
          rw [← ha_eq, ← hb_eq, heq]; omega
      · refine (min_le_left _ _).trans_lt ?_
        have hba_val : b.val ≤ a.val := by
          have : L * (b₁ + 1) ≤ L * a₁ := Nat.mul_le_mul_left L hlt
          rw [Nat.mul_add, mul_one] at this; omega
        rw [val_sub_of_le hba_val]
        have hmul : L * (a₁ - b₁ + 1) ≤ L * q := Nat.mul_le_mul_left L (by omega)
        have hdiff : L * (a₁ - b₁) + L * b₁ = L * a₁ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
        rw [Nat.mul_add, mul_one] at hmul
        omega
    · rw [val_sub_of_lt (by rw [hav, hbv]; exact hab'), hav, hbv] at hab
      refine (min_le_left _ _).trans_lt ?_
      have hab_val : a.val < b.val := by
        have : L * (a₁ + 1) ≤ L * b₁ := Nat.mul_le_mul_left L hab'
        rw [Nat.mul_add, mul_one] at this; omega
      rw [val_sub_of_lt hab_val]
      have hmul : L * (p + a₁ - b₁ + 1) ≤ L * q := Nat.mul_le_mul_left L (by omega)
      have hdiff : L * (p + a₁ - b₁) + L * b₁ = L * p + L * a₁ := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add]
      rw [Nat.mul_add, mul_one] at hmul
      omega
  unfold circDist at h
  rcases min_lt_iff.mp h with h1 | h2
  · exact hhalf y z h1
  · rw [circDist_comm]
    exact hhalf z y h2

end BraceletProof
end GoodBox
