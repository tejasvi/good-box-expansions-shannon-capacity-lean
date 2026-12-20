import GoodBox.Spec
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polynomial-ring setup and `B' Q = M` factorization for Theorem 5.2

Defines the cyclic shift permutation `finShift d` and proves its sign `(-1)^(d - 1)`. Promotes
the integer parameter `k` to the indeterminate `X : Polynomial ℤ` and proves the factorization
`BP * QP = MP`, the exact determinant `QP.det`, and `QP.det ≠ 0`.
-/

namespace GoodBox

namespace BPZProof

/-! ### Cyclic shift permutation on `Fin d` and its sign -/

/-- Cyclic shift `0 ↦ 1 ↦ ⋯ ↦ d - 1 ↦ 0` on `Fin d` (`d ≥ 1`). -/
def finShift (d : ℕ) (hd : 1 ≤ d) : Equiv.Perm (Fin d) where
  toFun j := if h : j.1 + 1 < d then ⟨j.1 + 1, h⟩ else ⟨0, by omega⟩
  invFun j := if h : 0 < j.1 then ⟨j.1 - 1, by omega⟩ else ⟨d - 1, by omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    by_cases h1 : j.1 + 1 < d
    · have h2 : 0 < j.1 + 1 := by omega
      simp [h1, h2]
    · have h2 : ¬ (0 : ℕ) < 0 := by omega
      simp [h1]
      omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    by_cases h1 : 0 < j.1
    · have h2 : j.1 - 1 + 1 < d := by omega
      simp [h1, h2]
      omega
    · have h2 : ¬ d - 1 + 1 < d := by omega
      simp [h1, h2]
      omega

theorem finShift_apply_lt {d : ℕ} (hd : 1 ≤ d) {j : Fin d} (hj : j.1 + 1 < d) :
    (finShift d hd j).1 = j.1 + 1 := by
  simp [finShift, hj]

theorem finShift_apply_last {d : ℕ} (hd : 1 ≤ d) {j : Fin d} (hj : j.1 = d - 1) :
    (finShift d hd j).1 = 0 := by
  have hnot : ¬ j.1 + 1 < d := by omega
  simp [finShift, hnot]

/-- Sign of the `d`-cycle `finShift d`: `(-1)^(d - 1)`. -/
theorem sign_finShift : ∀ (d : ℕ) (hd : 1 ≤ d),
    Equiv.Perm.sign (finShift d hd) = (-1 : ℤˣ) ^ (d - 1)
  | 0, hd => by omega
  | 1, hd => by
    have h1 : finShift 1 hd = 1 := by ext j; fin_cases j; rfl
    rw [h1, map_one]; rfl
  | m + 2, hd => by
    let σ : Equiv.Perm (Fin (m + 2)) := finShift (m + 2) hd
    let a : Fin (m + 2) := ⟨m, by omega⟩
    let b : Fin (m + 2) := ⟨m + 1, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap a b
    let S : Finset (Fin (m + 2)) := Finset.univ.erase b
    let e : Fin (m + 1) ≃ S :=
      { toFun := fun i => ⟨⟨i.1, by omega⟩, Finset.mem_erase.2 ⟨by
          intro h; have := congrArg Fin.val h; dsimp [b] at this; omega, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1.1, by
          have hne : x.1 ≠ b := (Finset.mem_erase.1 x.2).1
          have hv : x.1.1 ≠ m + 1 := fun h => hne (Fin.ext h)
          omega⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun x => Subtype.ext (Fin.ext rfl) }
    let ρ : Equiv.Perm S := e.symm.trans ((finShift (m + 1) (by omega)).trans e)
    have hprod : σ * τ = Equiv.Perm.ofSubtype ρ := by
      ext j
      change (σ (τ j)).1 = (Equiv.Perm.ofSubtype ρ j).1
      by_cases hjb : j = b
      · subst hjb
        have hnot : b ∉ S := Finset.notMem_erase b Finset.univ
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ hnot]
        rw [show τ b = a from Equiv.swap_apply_right a b]
        exact finShift_apply_lt hd (by dsimp [a]; omega)
      · have hjS : j ∈ S := Finset.mem_erase.2 ⟨hjb, Finset.mem_univ j⟩
        rw [Equiv.Perm.ofSubtype_apply_of_mem ρ hjS]
        have hjlt : j.1 < m + 1 := by
          have : j.1 ≠ m + 1 := fun h => hjb (Fin.ext h)
          omega
        by_cases hja : j = a
        · subst hja
          rw [show τ a = b from Equiv.swap_apply_left a b,
            finShift_apply_last hd rfl]
          exact (finShift_apply_last (by omega : 1 ≤ m + 1) (j := e.symm ⟨a, hjS⟩) rfl).symm
        · have hjlt' : j.1 < m := by
            have : j.1 ≠ m := fun h => hja (Fin.ext h)
            omega
          rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hja hjb,
            finShift_apply_lt hd (by omega)]
          exact (finShift_apply_lt (by omega : 1 ≤ m + 1) (j := e.symm ⟨j, hjS⟩)
            (by dsimp [e]; omega)).symm
    have hsign_ρ : Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ m := by
      have hconj : ρ = e.permCongr (finShift (m + 1) (by omega)) := rfl
      rw [hconj, Equiv.Perm.sign_permCongr, sign_finShift (m + 1) (by omega)]
      rfl
    have hsign_prod := congrArg Equiv.Perm.sign hprod
    rw [map_mul, Equiv.Perm.sign_ofSubtype, hsign_ρ, Equiv.Perm.sign_swap hab] at hsign_prod
    have hmul := congrArg (· * (-1 : ℤˣ)) hsign_prod
    simp only [mul_assoc] at hmul
    have hneg1 : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
    rw [hneg1, mul_one] at hmul
    rw [hmul, show m + 2 - 1 = m + 1 from by omega, pow_succ]

/-! ### Polynomial-ring versions of the BPZ perturbation matrices -/

section PolyBPZ

variable (d b t r : ℕ)

abbrev PInt := Polynomial ℤ

noncomputable def bP : PInt := ((b : ℤ) : PInt)
noncomputable def tP : PInt := ((t : ℤ) : PInt)
noncomputable def rP : PInt := ((r : ℤ) : PInt)
noncomputable def KP : PInt := Polynomial.X

noncomputable def aP : PInt := KP * bP b ^ d + tP t * bP b ^ (d - 1) + rP r
noncomputable def DP : PInt := KP * bP b ^ (d - 1) + tP t * bP b ^ (d - 2)
noncomputable def pP : PInt := aP d b t r ^ (d - 2) * (KP * aP d b t r + tP t * DP d b t)
noncomputable def qP : PInt :=
  aP d b t r ^ (d - 3) * (KP * bP b * aP d b t r + tP t * (aP d b t r - rP r))
noncomputable def pdivP : PInt := aP d b t r ^ (d - 3) * (KP * aP d b t r + tP t * DP d b t)

noncomputable def BP : Matrix (Fin d) (Fin d) PInt :=
  Matrix.of fun i j =>
    if i = j then DP d b t
    else if i.1 < j.1 then -(rP r * bP b ^ (j.1 - i.1 - 1))
    else
      KP * bP b ^ (d - (i.1 - j.1 + 1)) +
        if i.1 < d - 1 then tP t * bP b ^ (d - 2 - (i.1 - j.1)) else 0

noncomputable def XP : Matrix (Fin d) (Fin d) PInt :=
  Matrix.of fun i j =>
    if 0 < i.1 ∧ i.1 < d - 1 ∧ j.1 + 1 = i.1 then -(pdivP d b t r)
    else if i.1 = d - 1 ∧ j.1 = d - 2 then -(KP * aP d b t r ^ (d - 2))
    else if i.1 = d - 1 ∧ j.1 = d - 1 then rP r * tP t * aP d b t r ^ (d - 3)
    else if i.1 = 0 ∧ j.1 = d - 2 then rP r * tP t * bP b ^ (d - 2) * aP d b t r ^ (d - 3)
    else if i.1 = 0 ∧ j.1 = d - 1 then rP r * aP d b t r ^ (d - 2)
    else 0

noncomputable def AP : Matrix (Fin d) (Fin d) PInt :=
  qP d b t r • (1 : Matrix (Fin d) (Fin d) PInt) + XP d b t r

noncomputable def QP : Matrix (Fin d) (Fin d) PInt :=
  Matrix.of fun i j =>
    if i = j then -(KP * bP b)
    else if i.1 = j.1 + 1 then KP
    else if i.1 = 0 ∧ j.1 = d - 1 then -(rP r)
    else 0

noncomputable def MP : Matrix (Fin d) (Fin d) PInt :=
  Matrix.of fun i j =>
    if i = j then -(KP * aP d b t r)
    else if i.1 = d - 1 ∧ j.1 = d - 2 then KP * tP t * bP b ^ (d - 2)
    else if i.1 < d - 1 ∧ j.1 = d - 1 then -(rP r * tP t * bP b ^ (d - 2 - i.1))
    else 0

theorem bP_mul_DP (hd : 3 ≤ d) : bP b * DP d b t = aP d b t r - rP r := by
  unfold DP aP
  have h1 : bP b ^ d = bP b * bP b ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  have h2 : bP b ^ (d - 1) = bP b * bP b ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    ring
  rw [h1, h2]
  ring

theorem aP_mul_pdivP (hd : 3 ≤ d) : aP d b t r * pdivP d b t r = pP d b t r := by
  unfold pdivP pP
  have h : d - 2 = (d - 3) + 1 := by omega
  rw [h, pow_succ]
  ring

theorem bP_mul_pdivP (hd : 3 ≤ d) : bP b * pdivP d b t r = qP d b t r := by
  unfold pdivP qP
  have h := bP_mul_DP d b t r hd
  calc bP b * (aP d b t r ^ (d - 3) * (KP * aP d b t r + tP t * DP d b t))
      = aP d b t r ^ (d - 3) * (KP * bP b * aP d b t r + tP t * (bP b * DP d b t)) := by ring
    _ = aP d b t r ^ (d - 3) * (KP * bP b * aP d b t r + tP t * (aP d b t r - rP r)) := by rw [h]

theorem bP_mul_pP (hd : 3 ≤ d) : bP b * pP d b t r = aP d b t r * qP d b t r := by
  rw [← aP_mul_pdivP d b t r hd, ← bP_mul_pdivP d b t r hd]
  ring

theorem qP_add_rt (hd : 3 ≤ d) :
    qP d b t r + rP r * tP t * aP d b t r ^ (d - 3) =
      aP d b t r ^ (d - 2) * (KP * bP b + tP t) := by
  unfold qP
  have h : d - 2 = (d - 3) + 1 := by omega
  rw [h, pow_succ]
  ring

theorem BP_mul_QP (hd : 3 ≤ d) : BP d b t r * QP d b r = MP d b t r := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hj : j.1 < d - 1
  · let j1 : Fin d := ⟨j.1 + 1, by omega⟩
    have hj_ne : j ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j1] at this; omega
    have hsum : (∑ l : Fin d, BP d b t r i l * QP d b r l j) =
        BP d b t r i j * (-(KP * bP b)) + BP d b t r i j1 * KP := by
      have hsupp : ∀ l : Fin d, l ∉ ({j, j1} : Finset (Fin d)) →
          BP d b t r i l * QP d b r l j = 0 := fun l hl => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hQ : QP d b r l j = 0 := by
          simp only [QP, Matrix.of_apply]
          have h1 : l ≠ j := hl.1
          have h2 : ¬ l.1 = j.1 + 1 := fun h => hl.2 (Fin.ext h)
          have h3 : ¬ (l.1 = 0 ∧ j.1 = d - 1) := by omega
          simp [h1, h2, h3]
        rw [hQ, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ {j, j1}) (fun l _ hl => hsupp l hl),
        Finset.sum_pair hj_ne]
      congr 1
      · simp [QP]
      · simp only [QP, Matrix.of_apply]
        have h1 : j1 ≠ j := hj_ne.symm
        have h2 : j1.1 = j.1 + 1 := rfl
        simp [h1, h2]
    rw [hsum]
    have hbd := bP_mul_DP d b t r hd
    by_cases hij : i = j
    · subst hij
      have hi1 : i ≠ j1 := hj_ne
      have hilt : i.1 < j1.1 := by dsimp [j1]; omega
      have hexp : j1.1 - i.1 - 1 = 0 := by dsimp [j1]; omega
      have hBPi : BP d b t r i i = DP d b t := by simp [BP]
      have hBP1 : BP d b t r i j1 = -(rP r) := by
        rw [BP, Matrix.of_apply, ite_eq_right hi1, ite_eq_left hilt, hexp, pow_zero, mul_one]
      have hMPi : MP d b t r i i = -(KP * aP d b t r) := by simp [MP]
      rw [hBPi, hBP1, hMPi]
      calc DP d b t * -(KP * bP b) + -(rP r) * KP
          = -(KP * (bP b * DP d b t)) - KP * rP r := by ring
        _ = -(KP * (aP d b t r - rP r)) - KP * rP r := by rw [hbd]
        _ = -(KP * aP d b t r) := by ring
    · by_cases hij1 : i = j1
      · subst hij1
        have hnotlt : ¬ j1.1 < j.1 := by dsimp [j1]; omega
        have he1 : d - (j1.1 - j.1 + 1) = d - 2 := by dsimp [j1]; omega
        by_cases hjlast : j1.1 < d - 1
        · have he2 : d - 2 - (j1.1 - j.1) = d - 3 := by dsimp [j1]; omega
          have hne_last : ¬ (j1.1 = d - 1 ∧ j.1 = d - 2) := by omega
          have hne_jlast : ¬ (j1.1 < d - 1 ∧ j.1 = d - 1) := by omega
          have hBPj : BP d b t r j1 j =
              KP * bP b ^ (d - 2) + tP t * bP b ^ (d - 3) := by
            rw [BP, Matrix.of_apply, ite_eq_right hij, ite_eq_right hnotlt, he1, ite_eq_left hjlast, he2]
          have hBP1 : BP d b t r j1 j1 = DP d b t := by simp [BP]
          have hMP1 : MP d b t r j1 j = 0 := by
            rw [MP, Matrix.of_apply, ite_eq_right hij, ite_eq_right hne_last, ite_eq_right hne_jlast]
          rw [hBPj, hBP1, hMP1, DP]
          have hd1 : bP b ^ (d - 1) = bP b ^ (d - 2) * bP b := by
            conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
          have hd2 : bP b ^ (d - 2) = bP b ^ (d - 3) * bP b := by
            conv_lhs => rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
          rw [hd1, hd2]
          ring
        · have hj1eq : j1.1 = d - 1 := by omega
          have hjeq : j.1 = d - 2 := by dsimp [j1] at hj1eq; omega
          have hBPj : BP d b t r j1 j = KP * bP b ^ (d - 2) := by
            rw [BP, Matrix.of_apply, ite_eq_right hij, ite_eq_right hnotlt, he1,
              ite_eq_right hjlast, add_zero]
          have hBP1 : BP d b t r j1 j1 = DP d b t := by simp [BP]
          have hMP1 : MP d b t r j1 j = KP * tP t * bP b ^ (d - 2) := by
            rw [MP, Matrix.of_apply, ite_eq_right hij, ite_eq_left ⟨hj1eq, hjeq⟩]
          rw [hBPj, hBP1, hMP1, DP]
          have hd1 : bP b ^ (d - 1) = bP b ^ (d - 2) * bP b := by
            conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
          rw [hd1]
          ring
      · have hM0 : MP d b t r i j = 0 := by
          simp only [MP, Matrix.of_apply]
          have h1 : ¬ (i.1 = d - 1 ∧ j.1 = d - 2) := fun ⟨hi, hj'⟩ =>
            hij1 (Fin.ext (by dsimp [j1]; omega))
          have h2 : ¬ (i.1 < d - 1 ∧ j.1 = d - 1) := by omega
          simp [hij, h1, h2]
        rw [hM0]
        by_cases hilt : i.1 < j.1
        · have hilt1 : i.1 < j1.1 := by dsimp [j1]; omega
          have hexp : j1.1 - i.1 - 1 = (j.1 - i.1 - 1) + 1 := by dsimp [j1]; omega
          have hBPj : BP d b t r i j = -(rP r * bP b ^ (j.1 - i.1 - 1)) := by
            rw [BP, Matrix.of_apply, ite_eq_right hij, ite_eq_left hilt]
          have hBP1 : BP d b t r i j1 = -(rP r * bP b ^ ((j.1 - i.1 - 1) + 1)) := by
            rw [BP, Matrix.of_apply, ite_eq_right hij1, ite_eq_left hilt1, hexp]
          rw [hBPj, hBP1, pow_succ]
          ring
        · have hnotlt1 : ¬ i.1 < j1.1 := by
            have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
            have : i.1 ≠ j1.1 := fun h => hij1 (Fin.ext h)
            dsimp [j1] at this ⊢; omega
          have he1 : d - (i.1 - j1.1 + 1) = (d - (i.1 - j.1 + 1)) + 1 := by
            have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
            have : i.1 ≠ j1.1 := fun h => hij1 (Fin.ext h)
            dsimp [j1] at this ⊢; omega
          by_cases hilast : i.1 < d - 1
          · have he2 : d - 2 - (i.1 - j1.1) = (d - 2 - (i.1 - j.1)) + 1 := by
              have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
              have : i.1 ≠ j1.1 := fun h => hij1 (Fin.ext h)
              dsimp [j1] at this ⊢; omega
            have hBPj : BP d b t r i j =
                KP * bP b ^ (d - (i.1 - j.1 + 1)) + tP t * bP b ^ (d - 2 - (i.1 - j.1)) := by
              rw [BP, Matrix.of_apply, ite_eq_right hij, ite_eq_right hilt, ite_eq_left hilast]
            have hBP1 : BP d b t r i j1 =
                KP * bP b ^ ((d - (i.1 - j.1 + 1)) + 1) +
                  tP t * bP b ^ ((d - 2 - (i.1 - j.1)) + 1) := by
              rw [BP, Matrix.of_apply, ite_eq_right hij1, ite_eq_right hnotlt1, he1,
                ite_eq_left hilast, he2]
            rw [hBPj, hBP1, pow_succ, pow_succ]
            ring
          · have hBPj : BP d b t r i j = KP * bP b ^ (d - (i.1 - j.1 + 1)) := by
              rw [BP, Matrix.of_apply, ite_eq_right hij, ite_eq_right hilt, ite_eq_right hilast,
                add_zero]
            have hBP1 : BP d b t r i j1 = KP * bP b ^ ((d - (i.1 - j.1 + 1)) + 1) := by
              rw [BP, Matrix.of_apply, ite_eq_right hij1, ite_eq_right hnotlt1, he1,
                ite_eq_right hilast, add_zero]
            rw [hBPj, hBP1, pow_succ]
            ring
  · have hjeq : j.1 = d - 1 := by omega
    let z0 : Fin d := ⟨0, by omega⟩
    have hz_ne : z0 ≠ j := fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega
    have hsum : (∑ l : Fin d, BP d b t r i l * QP d b r l j) =
        BP d b t r i z0 * (-(rP r)) + BP d b t r i j * (-(KP * bP b)) := by
      have hsupp : ∀ l : Fin d, l ∉ ({z0, j} : Finset (Fin d)) →
          BP d b t r i l * QP d b r l j = 0 := fun l hl => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hQ : QP d b r l j = 0 := by
          simp only [QP, Matrix.of_apply]
          have h1 : l ≠ j := hl.2
          have h2 : ¬ l.1 = j.1 + 1 := by omega
          have h3 : ¬ (l.1 = 0 ∧ j.1 = d - 1) := fun ⟨h0, _⟩ => hl.1 (Fin.ext h0)
          simp [h1, h2, h3]
        rw [hQ, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ {z0, j}) (fun l _ hl => hsupp l hl),
        Finset.sum_pair hz_ne]
      congr 1
      · simp only [QP, Matrix.of_apply]
        have h1 : z0 ≠ j := hz_ne
        have h3 : z0.1 = 0 ∧ j.1 = d - 1 := ⟨rfl, hjeq⟩
        simp [h1, h3]
      · simp [QP]
    rw [hsum]
    have hbd := bP_mul_DP d b t r hd
    by_cases hiz : i = z0
    · subst hiz
      have hlt : z0.1 < j.1 := by dsimp [z0]; omega
      have hexp : j.1 - z0.1 - 1 = d - 2 := by dsimp [z0]; omega
      have hne_last : ¬ (z0.1 = d - 1 ∧ j.1 = d - 2) := by dsimp [z0]; omega
      have hBP0 : BP d b t r z0 z0 = DP d b t := by simp [BP]
      have hBPj : BP d b t r z0 j = -(rP r * bP b ^ (d - 2)) := by
        rw [BP, Matrix.of_apply, ite_eq_right hz_ne, ite_eq_left hlt, hexp]
      have hMPj : MP d b t r z0 j = -(rP r * tP t * bP b ^ (d - 2)) := by
        rw [MP, Matrix.of_apply, ite_eq_right hz_ne, ite_eq_right hne_last,
          ite_eq_left ⟨by dsimp [z0]; omega, hjeq⟩]
        rfl
      rw [hBP0, hBPj, hMPj, DP]
      have hd1 : bP b ^ (d - 1) = bP b ^ (d - 2) * bP b := by
        conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
      rw [hd1]
      ring
    · by_cases hij : i = j
      · subst hij
        have hnotlt : ¬ i.1 < z0.1 := by dsimp [z0]; omega
        have hexp : d - (i.1 - z0.1 + 1) = 0 := by dsimp [z0]; omega
        have hnotlast : ¬ i.1 < d - 1 := by omega
        have hBPz : BP d b t r i z0 = KP := by
          rw [BP, Matrix.of_apply, ite_eq_right hz_ne.symm, ite_eq_right hnotlt, hexp,
            ite_eq_right hnotlast, pow_zero, mul_one, add_zero]
        have hBPj : BP d b t r i i = DP d b t := by simp [BP]
        have hMPj : MP d b t r i i = -(KP * aP d b t r) := by simp [MP]
        rw [hBPz, hBPj, hMPj]
        calc KP * -(rP r) + DP d b t * -(KP * bP b)
            = -(KP * (bP b * DP d b t)) - KP * rP r := by ring
          _ = -(KP * (aP d b t r - rP r)) - KP * rP r := by rw [hbd]
          _ = -(KP * aP d b t r) := by ring
      · have hilt : i.1 < j.1 := by
          have : i.1 ≠ d - 1 := fun h => hij (Fin.ext (by omega))
          omega
        have hnotlt : ¬ i.1 < z0.1 := by dsimp [z0]; omega
        have hilast : i.1 < d - 1 := by omega
        have he1 : d - (i.1 - z0.1 + 1) = (d - 2 - i.1) + 1 := by dsimp [z0]; omega
        have he2 : d - 2 - (i.1 - z0.1) = d - 2 - i.1 := by rfl
        have he3 : j.1 - i.1 - 1 = d - 2 - i.1 := by omega
        have hne_last : ¬ (i.1 = d - 1 ∧ j.1 = d - 2) := by omega
        have hBPz : BP d b t r i z0 =
            KP * bP b ^ ((d - 2 - i.1) + 1) + tP t * bP b ^ (d - 2 - i.1) := by
          rw [BP, Matrix.of_apply, ite_eq_right hiz, ite_eq_right hnotlt, he1,
            ite_eq_left hilast, he2]
        have hBPj : BP d b t r i j = -(rP r * bP b ^ (d - 2 - i.1)) := by
          rw [BP, Matrix.of_apply, ite_eq_right hij, ite_eq_left hilt, he3]
        have hMPj : MP d b t r i j = -(rP r * tP t * bP b ^ (d - 2 - i.1)) := by
          rw [MP, Matrix.of_apply, ite_eq_right hij, ite_eq_right hne_last,
            ite_eq_left ⟨hilast, hjeq⟩]
        rw [hBPz, hBPj, hMPj, pow_succ]
        ring

theorem QP_det (hd : 3 ≤ d) :
    (QP d b r).det = (-1 : PInt) ^ d * KP ^ (d - 1) * (KP * bP b ^ d + rP r) := by
  classical
  rw [Matrix.det_apply]
  let cyc : Equiv.Perm (Fin d) := finShift d (by omega)
  have hcyc_ne : (1 : Equiv.Perm (Fin d)) ≠ cyc := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) ⟨0, by omega⟩
    have hv : (0 : ℕ) = (cyc ⟨0, by omega⟩).1 := congrArg Fin.val h0
    have hc : (cyc ⟨0, by omega⟩).1 = 1 :=
      finShift_apply_lt (by omega : 1 ≤ d) (j := ⟨0, by omega⟩) (by dsimp; omega)
    rw [hc] at hv; omega
  have hsupp : ∀ σ : Equiv.Perm (Fin d), σ ∉ ({1, cyc} : Finset (Equiv.Perm (Fin d))) →
      Equiv.Perm.sign σ • ∏ j : Fin d, QP d b r (σ j) j = 0 := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    suffices h0 : (∏ j : Fin d, QP d b r (σ j) j) = 0 by rw [h0, smul_zero]
    by_contra hne
    have hnz : ∀ j : Fin d, QP d b r (σ j) j ≠ 0 := fun j hj =>
      hne (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hstep : ∀ j : Fin d, σ j = j ∨ σ j = cyc j := fun j => by
      have hj := hnz j
      simp only [QP, Matrix.of_apply] at hj
      split_ifs at hj with h1 h2 h3
      · exact Or.inl h1
      · refine Or.inr (Fin.ext ?_)
        have hlt : j.1 + 1 < d := by omega
        rw [finShift_apply_lt (by omega) hlt, h2]
      · refine Or.inr (Fin.ext ?_)
        rw [finShift_apply_last (by omega) h3.2, h3.1]
      · exact (hj rfl).elim
    rcases hstep ⟨0, by omega⟩ with h0 | h0
    · apply hσ.1
      ext j
      suffices hall : ∀ m : ℕ, ∀ hm : m < d, (σ ⟨m, hm⟩).1 = m from hall j.1 j.2
      intro m
      induction m with
      | zero => intro _; exact congrArg Fin.val h0
      | succ m ih =>
        intro hm
        rcases hstep ⟨m + 1, hm⟩ with heq | heq
        · exact congrArg Fin.val heq
        · exfalso
          by_cases hlast : m + 1 = d - 1
          · have hcy := finShift_apply_last (by omega : 1 ≤ d) (j := ⟨m + 1, hm⟩) hlast
            have hσ0 : σ ⟨m + 1, hm⟩ = σ ⟨0, by omega⟩ := by
              rw [h0, heq]; exact Fin.ext hcy
            have := congrArg Fin.val (σ.injective hσ0)
            dsimp at this; omega
          · suffices hup : ∀ k : ℕ, ∀ hk : m + 1 + k < d,
                σ ⟨m + 1 + k, hk⟩ = cyc ⟨m + 1 + k, hk⟩ by
              have hlast' := hup (d - 1 - (m + 1)) (by omega)
              have hcy := finShift_apply_last (by omega : 1 ≤ d)
                (j := ⟨m + 1 + (d - 1 - (m + 1)), by omega⟩) (by dsimp; omega)
              have hσ0 : σ ⟨m + 1 + (d - 1 - (m + 1)), by omega⟩ = σ ⟨0, by omega⟩ := by
                rw [h0, hlast']; exact Fin.ext hcy
              have := congrArg Fin.val (σ.injective hσ0)
              dsimp at this; omega
            intro k
            induction k with
            | zero => intro _; exact heq
            | succ k ihk =>
              intro hk
              have hp := ihk (by omega)
              have hcy : (cyc ⟨m + 1 + k, by omega⟩).1 = m + 1 + (k + 1) := by
                rw [finShift_apply_lt (by omega) (by dsimp; omega)]; dsimp; omega
              rcases hstep ⟨m + 1 + (k + 1), hk⟩ with hfix | hcy'
              · have : σ ⟨m + 1 + k, by omega⟩ = σ ⟨m + 1 + (k + 1), hk⟩ := by
                  rw [hp, hfix]; exact Fin.ext hcy
                have := congrArg Fin.val (σ.injective this)
                dsimp at this; omega
              · exact hcy'
    · apply hσ.2
      ext j
      suffices hall : ∀ m : ℕ, ∀ hm : m < d, σ ⟨m, hm⟩ = cyc ⟨m, hm⟩ from
        congrArg Fin.val (hall j.1 j.2)
      intro m
      induction m with
      | zero => intro _; exact h0
      | succ m ih =>
        intro hm
        have hp := ih (by omega)
        have hcy : (cyc ⟨m, by omega⟩).1 = m + 1 := finShift_apply_lt (by omega) (by omega)
        rcases hstep ⟨m + 1, hm⟩ with hfix | hcy'
        · exfalso
          have : σ ⟨m, by omega⟩ = σ ⟨m + 1, hm⟩ := by rw [hp, hfix]; exact Fin.ext hcy
          have := congrArg Fin.val (σ.injective this)
          dsimp at this; omega
        · exact hcy'
  rw [← Finset.sum_subset (Finset.subset_univ {1, cyc}) (fun σ _ hσ => hsupp σ hσ),
    Finset.sum_pair hcyc_ne]
  have h1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) •
      ∏ j : Fin d, QP d b r ((1 : Equiv.Perm (Fin d)) j) j =
      (-1 : PInt) ^ d * KP ^ d * bP b ^ d := by
    rw [map_one, one_smul]
    have hprod : (∏ j : Fin d, QP d b r j j) = ∏ _j : Fin d, -(KP * bP b) :=
      Finset.prod_congr rfl fun j _ => by simp [QP]
    change (∏ j : Fin d, QP d b r j j) = _
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_eq_neg_one_mul,
      mul_pow, mul_pow, mul_assoc]
  have h2 : Equiv.Perm.sign cyc • ∏ j : Fin d, QP d b r (cyc j) j =
      (-1 : PInt) ^ d * KP ^ (d - 1) * rP r := by
    rw [sign_finShift d (by omega), Units.smul_def, zsmul_eq_mul]
    let last : Fin d := ⟨d - 1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last)]
    have hlast : QP d b r (cyc last) last = -(rP r) := by
      have hc : (cyc last).1 = 0 := finShift_apply_last (by omega) rfl
      have hne : cyc last ≠ last := fun h => by
        have hv : (cyc last).1 = last.1 := congrArg Fin.val h
        rw [hc] at hv; dsimp [last] at hv; omega
      have hne2 : ¬ (0 : ℕ) = last.1 + 1 := by omega
      rw [QP, Matrix.of_apply, ite_eq_right hne, hc, ite_eq_right hne2, ite_eq_left ⟨rfl, rfl⟩]
    have hrest : (∏ j ∈ Finset.univ.erase last, QP d b r (cyc j) j) = KP ^ (d - 1) := by
      have hterm : ∀ j ∈ Finset.univ.erase last, QP d b r (cyc j) j = KP := fun j hj => by
        have hjne : j ≠ last := Finset.ne_of_mem_erase hj
        have hjlt : j.1 + 1 < d := by
          have : j.1 ≠ d - 1 := fun h => hjne (Fin.ext h)
          omega
        have hc : (cyc j).1 = j.1 + 1 := finShift_apply_lt (by omega) hjlt
        have hne : cyc j ≠ j := fun h => by have := congrArg Fin.val h; omega
        simp [QP, hne, hc]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hlast, hrest]
    have hsign : ((((-1 : ℤˣ) ^ (d - 1) : ℤˣ) : ℤ) : PInt) = (-1 : PInt) ^ (d - 1) := by
      push_cast; rfl
    rw [hsign]
    have hd1 : (-1 : PInt) ^ d = (-1 : PInt) ^ (d - 1) * (-1 : PInt) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [hd1]
    ring
  rw [h1, h2]
  have hd1 : KP ^ d = KP ^ (d - 1) * KP := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [hd1]
  ring

theorem QP_det_ne_zero (hd : 3 ≤ d) (hb : 1 ≤ b) : (QP d b r).det ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun f : PInt => f.coeff d) (h0 ▸ QP_det d b r hd)
  rw [Polynomial.coeff_zero] at hcoeff
  have hexp : (-1 : PInt) ^ d * KP ^ (d - 1) * (KP * bP b ^ d + rP r) =
      Polynomial.C ((-1 : ℤ) ^ d * (b : ℤ) ^ d) * Polynomial.X ^ d +
        Polynomial.C ((-1 : ℤ) ^ d * (r : ℤ)) * Polynomial.X ^ (d - 1) := by
    have hX : (Polynomial.X : PInt) ^ d = Polynomial.X ^ (d - 1) * Polynomial.X := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    unfold KP bP rP
    simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast, Int.cast_natCast]
    rw [hX]
    ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
    ite_eq_left rfl, ite_eq_right (show d ≠ d - 1 by omega), add_zero] at hcoeff
  have hne : (-1 : ℤ) ^ d * (b : ℤ) ^ d ≠ 0 :=
    mul_ne_zero (pow_ne_zero d (by norm_num)) (pow_ne_zero d (by omega))
  exact hne hcoeff.symm

end PolyBPZ

end BPZProof

end GoodBox
