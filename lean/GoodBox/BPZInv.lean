import GoodBox.BPZPoly

/-!
# Section 5, Theorem 5.2 (part 1): exact determinant `det(B') = p'` and inverse `A' B' = p' I`

Computes `det(M) = p' det(Q)` and verifies `A' M = p' Q` over `Polynomial ℤ`, cancels `det(Q) ≠ 0`
in `Polynomial ℤ` to obtain `BP.det = pP` and `AP * BP = pP • 1`, and evaluates at `(k : ℤ)`.
-/

namespace GoodBox

namespace BPZProof

section PolyInv

variable (d b t r : ℕ)

private theorem MP_det (hd : 3 ≤ d) : (MP d b t r).det = pP d b t r * (QP d b r).det := by
  classical
  rw [Matrix.det_apply]
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i2 : Fin d := ⟨d - 1, by omega⟩
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let sw : Equiv.Perm (Fin d) := Equiv.swap i1 i2
  have hsw_ne : (1 : Equiv.Perm (Fin d)) ≠ sw := fun h => by
    have h0 := congrFun (congrArg DFunLike.coe h) i1
    simp [sw] at h0
    exact h12 h0
  have hsupp : ∀ σ : Equiv.Perm (Fin d), σ ∉ ({1, sw} : Finset (Equiv.Perm (Fin d))) →
      Equiv.Perm.sign σ • ∏ j : Fin d, MP d b t r (σ j) j = 0 := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    suffices h0 : (∏ j : Fin d, MP d b t r (σ j) j) = 0 by rw [h0, smul_zero]
    by_contra hne
    have hnz : ∀ j : Fin d, MP d b t r (σ j) j ≠ 0 := fun j hj =>
      hne (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hfix : ∀ j : Fin d, j.1 < d - 2 → σ j = j := fun j hj => by
      have h := hnz j
      simp only [MP, Matrix.of_apply] at h
      split_ifs at h with h1 h2 h3
      · exact h1
      · omega
      · omega
      · exact (h rfl).elim
    have hσ1 : σ i1 = i1 ∨ σ i1 = i2 := by
      have h := hnz i1
      simp only [MP, Matrix.of_apply] at h
      split_ifs at h with h1 h2 h3
      · exact Or.inl h1
      · exact Or.inr (Fin.ext h2.1)
      · dsimp [i1] at h3; omega
      · exact (h rfl).elim
    have hσ2 : σ i2 = i1 ∨ σ i2 = i2 := by
      by_contra hnot
      push Not at hnot
      have hlt : (σ i2).1 < d - 2 := by
        have h1 : (σ i2).1 ≠ d - 2 := fun h => hnot.1 (Fin.ext h)
        have h2 : (σ i2).1 ≠ d - 1 := fun h => hnot.2 (Fin.ext h)
        omega
      have hfix2 := hfix (σ i2) hlt
      have h2 := σ.injective hfix2
      have := congrArg Fin.val h2
      dsimp [i2] at this; omega
    rcases hσ1 with h1 | h1
    · rcases hσ2 with h2 | h2
      · exact h12 (σ.injective (h1.trans h2.symm))
      · apply hσ.1
        ext j
        by_cases hj : j.1 < d - 2
        · exact congrArg Fin.val (hfix j hj)
        · by_cases hj1 : j = i1
          · subst hj1; exact congrArg Fin.val h1
          · have hj2 : j = i2 := Fin.ext (by
              have : j.1 ≠ d - 2 := fun h => hj1 (Fin.ext h); dsimp [i2]; omega)
            subst hj2; exact congrArg Fin.val h2
    · rcases hσ2 with h2 | h2
      · apply hσ.2
        ext j
        by_cases hj : j.1 < d - 2
        · rw [hfix j hj]
          have hne1 : j ≠ i1 := fun h => by subst h; dsimp [i1] at hj; omega
          have hne2 : j ≠ i2 := fun h => by subst h; dsimp [i2] at hj; omega
          simp [sw, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases hj1 : j = i1
          · subst hj1; simp [sw, h1]
          · have hj2 : j = i2 := Fin.ext (by
              have : j.1 ≠ d - 2 := fun h => hj1 (Fin.ext h); dsimp [i2]; omega)
            subst hj2; simp [sw, h2]
      · exact h12 (σ.injective (h1.trans h2.symm))
  rw [← Finset.sum_subset (Finset.subset_univ {1, sw}) (fun σ _ hσ => hsupp σ hσ),
    Finset.sum_pair hsw_ne]
  have h1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) •
      ∏ j : Fin d, MP d b t r ((1 : Equiv.Perm (Fin d)) j) j =
      (-(KP * aP d b t r)) ^ d := by
    rw [map_one, one_smul]
    change (∏ j : Fin d, MP d b t r j j) = _
    have hp : (∏ j : Fin d, MP d b t r j j) = ∏ _j : Fin d, -(KP * aP d b t r) :=
      Finset.prod_congr rfl fun j _ => by simp [MP]
    rw [hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : Equiv.Perm.sign sw • ∏ j : Fin d, MP d b t r (sw j) j =
      - ((-(KP * aP d b t r)) ^ (d - 2) * (KP * tP t * bP b ^ (d - 2)) * (-(rP r * tP t))) := by
    rw [Equiv.Perm.sign_swap h12, Units.smul_def, zsmul_eq_mul]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ i2⟩)]
    have hm1 : MP d b t r (sw i1) i1 = KP * tP t * bP b ^ (d - 2) := by
      simp [sw, MP, h12.symm, i1, i2]
    have hm2 : MP d b t r (sw i2) i2 = -(rP r * tP t) := by
      have hlt : i1.1 < d - 1 := by dsimp [i1]; omega
      have hexp : d - 2 - i1.1 = 0 := by dsimp [i1]; omega
      have hne_last : ¬ (i1.1 = d - 1 ∧ i2.1 = d - 2) := by dsimp [i1, i2]; omega
      simp [sw, MP, h12, hlt, hexp, hne_last, i2]
    have hrest : (∏ j ∈ (Finset.univ.erase i1).erase i2, MP d b t r (sw j) j) =
        (-(KP * aP d b t r)) ^ (d - 2) := by
      have hterm : ∀ j ∈ (Finset.univ.erase i1).erase i2,
          MP d b t r (sw j) j = -(KP * aP d b t r) := fun j hj => by
        have hne2 : j ≠ i2 := Finset.ne_of_mem_erase hj
        have hne1 : j ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        simp [MP]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ i2⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
      congr 1
    rw [hm1, hm2, hrest]
    ring
  rw [h1, h2, QP_det d b r hd]
  have hbd : bP b ^ d = bP b ^ (d - 2) * bP b ^ 2 := by
    conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
  have hbd1 : bP b ^ (d - 1) = bP b ^ (d - 2) * bP b := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  have halg : KP * aP d b t r ^ 2 + rP r * tP t ^ 2 * bP b ^ (d - 2) =
      (KP * bP b ^ d + rP r) * (KP * aP d b t r + tP t * DP d b t) := by
    unfold aP DP
    rw [hbd, hbd1]
    ring
  have hKa : (-(KP * aP d b t r)) ^ d =
      (-(KP * aP d b t r)) ^ (d - 2) * (-(KP * aP d b t r)) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hneg : (-1 : PInt) ^ d = (-1 : PInt) ^ (d - 2) * (-1 : PInt) ^ 2 := by
    conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
  have hK1 : KP ^ (d - 1) = KP ^ (d - 2) * KP := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  unfold pP
  calc (-(KP * aP d b t r)) ^ d +
        -((-(KP * aP d b t r)) ^ (d - 2) * (KP * tP t * bP b ^ (d - 2)) * -(rP r * tP t))
      = (-1 : PInt) ^ d * KP ^ (d - 1) * aP d b t r ^ (d - 2) *
          (KP * aP d b t r ^ 2 + rP r * tP t ^ 2 * bP b ^ (d - 2)) := by
        rw [hKa, hneg, hK1, neg_eq_neg_one_mul, mul_pow, mul_pow]
        ring
    _ = (-1 : PInt) ^ d * KP ^ (d - 1) * aP d b t r ^ (d - 2) *
          ((KP * bP b ^ d + rP r) * (KP * aP d b t r + tP t * DP d b t)) := by rw [halg]
    _ = aP d b t r ^ (d - 2) * (KP * aP d b t r + tP t * DP d b t) *
          ((-1 : PInt) ^ d * KP ^ (d - 1) * (KP * bP b ^ d + rP r)) := by ring

private theorem BP_det (hd : 3 ≤ d) (hb : 1 ≤ b) : (BP d b t r).det = pP d b t r := by
  have h := congrArg Matrix.det (BP_mul_QP d b t r hd)
  rw [Matrix.det_mul, MP_det d b t r hd] at h
  exact mul_right_cancel₀ (QP_det_ne_zero d b r hd hb) h

private theorem AP_mul_MP (hd : 3 ≤ d) :
    AP d b t r * MP d b t r = pP d b t r • QP d b r := by
  have hapdiv := aP_mul_pdivP d b t r hd
  have hbpdiv := bP_mul_pdivP d b t r hd
  have hbp := bP_mul_pP d b t r hd
  have hqadd := qP_add_rt d b t r hd
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi0 : i.1 = 0
  · let z0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨d - 2, by omega⟩
    let i2 : Fin d := ⟨d - 1, by omega⟩
    have hi_eq : i = z0 := Fin.ext hi0
    rw [hi_eq]
    have hz1 : z0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [z0, i1] at this; omega
    have hz2 : z0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [z0, i2] at this; omega
    have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hsum : (∑ l : Fin d, AP d b t r z0 l * MP d b t r l j) =
        qP d b t r * MP d b t r z0 j +
          rP r * tP t * bP b ^ (d - 2) * aP d b t r ^ (d - 3) * MP d b t r i1 j +
          rP r * aP d b t r ^ (d - 2) * MP d b t r i2 j := by
      have hsupp : ∀ l : Fin d, l ∉ ({z0, i1, i2} : Finset (Fin d)) →
          AP d b t r z0 l * MP d b t r l j = 0 := fun l hl => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hA : AP d b t r z0 l = 0 := by
          simp only [AP, XP, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
            smul_eq_mul, z0]
          have h1 : (⟨0, by omega⟩ : Fin d) ≠ l := Ne.symm hl.1
          have h2 : l.1 ≠ d - 2 := fun h => hl.2.1 (Fin.ext h)
          have h3 : l.1 ≠ d - 1 := fun h => hl.2.2 (Fin.ext h)
          simp [h1, h2, h3, show ¬ (0 : ℕ) = d - 1 by omega]
        rw [hA, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {z0, i1, i2}) (fun l _ hl => hsupp l hl),
        Finset.sum_insert (by simp [hz1, hz2]), Finset.sum_pair h12]
      have ha0 : AP d b t r z0 z0 = qP d b t r := by
        simp [AP, XP, z0, show ¬ (0 : ℕ) = d - 1 by omega, show ¬ (0 : ℕ) = d - 2 by omega]
      have ha1 : AP d b t r z0 i1 = rP r * tP t * bP b ^ (d - 2) * aP d b t r ^ (d - 3) := by
        simp [AP, XP, z0, i1, hz1, show ¬ (0 : ℕ) = d - 1 by omega, show ¬ d - 2 = d - 1 by omega]
      have ha2 : AP d b t r z0 i2 = rP r * aP d b t r ^ (d - 2) := by
        simp [AP, XP, z0, i2, hz2, show ¬ (0 : ℕ) = d - 1 by omega, show ¬ d - 1 = d - 2 by omega]
      rw [ha0, ha1, ha2, add_assoc]
    rw [hsum]
    by_cases hj0 : j = z0
    · subst hj0
      have hM0 : MP d b t r z0 z0 = -(KP * aP d b t r) := by simp [MP]
      have hM1 : MP d b t r i1 z0 = 0 := by
        simp [MP, i1, z0, hz1.symm, show ¬ (0 : ℕ) = d - 2 by omega, show ¬ (0 : ℕ) = d - 1 by omega]
      have hM2 : MP d b t r i2 z0 = 0 := by
        simp [MP, i2, z0, hz2.symm, show ¬ (0 : ℕ) = d - 2 by omega, show ¬ (0 : ℕ) = d - 1 by omega]
      rw [hM0, hM1, hM2]
      simp only [QP, Matrix.of_apply, ite_true, mul_zero, add_zero]
      linear_combination -KP * hbp.symm
    · by_cases hj1 : j = i1
      · subst hj1
        have hM0 : MP d b t r z0 i1 = 0 := by
          simp [MP, z0, i1, hz1, show ¬ (0 : ℕ) = d - 1 by omega, show ¬ d - 2 = d - 1 by omega]
        have hM1 : MP d b t r i1 i1 = -(KP * aP d b t r) := by simp [MP]
        have hM2 : MP d b t r i2 i1 = KP * tP t * bP b ^ (d - 2) := by
          simp [MP, i1, i2, h12.symm]
        have hQ : QP d b r z0 i1 = 0 := by
          simp [QP, z0, i1, hz1, show ¬ d - 2 = d - 1 by omega]
        rw [hM0, hM1, hM2, hQ, mul_zero, zero_add, mul_zero]
        have hd2 : d - 2 = (d - 3) + 1 := by omega
        rw [hd2, pow_succ]
        ring
      · by_cases hj2 : j = i2
        · subst hj2
          have hM0 : MP d b t r z0 i2 = -(rP r * tP t * bP b ^ (d - 2)) := by
            simp [MP, z0, i2, hz2, show ¬ (0 : ℕ) = d - 1 by omega, show (0 : ℕ) < d - 1 by omega]
          have hM1 : MP d b t r i1 i2 = -(rP r * tP t) := by
            have hlt : i1.1 < d - 1 := by dsimp [i1]; omega
            have hne : ¬ (i1.1 = d - 1 ∧ i2.1 = d - 2) := by dsimp [i1, i2]; omega
            simp [MP, i1, i2, h12, hlt, hne]
          have hM2 : MP d b t r i2 i2 = -(KP * aP d b t r) := by simp [MP]
          have hQ : QP d b r z0 i2 = -(rP r) := by
            simp [QP, z0, i2, hz2]
          rw [hM0, hM1, hM2, hQ]
          have hd1 : d - 1 = (d - 2) + 1 := by omega
          unfold pP DP
          calc qP d b t r * -(rP r * tP t * bP b ^ (d - 2)) +
                rP r * tP t * bP b ^ (d - 2) * aP d b t r ^ (d - 3) * -(rP r * tP t) +
                rP r * aP d b t r ^ (d - 2) * -(KP * aP d b t r)
              = -(rP r * tP t * bP b ^ (d - 2)) *
                  (qP d b t r + rP r * tP t * aP d b t r ^ (d - 3)) -
                rP r * KP * aP d b t r ^ (d - 2) * aP d b t r := by ring
            _ = -(rP r * tP t * bP b ^ (d - 2)) * (aP d b t r ^ (d - 2) * (KP * bP b + tP t)) -
                rP r * KP * aP d b t r ^ (d - 2) * aP d b t r := by rw [hqadd]
            _ = aP d b t r ^ (d - 2) *
                  (KP * aP d b t r + tP t * (KP * bP b ^ (d - 1) + tP t * bP b ^ (d - 2))) *
                -(rP r) := by rw [hd1, pow_succ]; ring
        · have hjne1 : j.1 ≠ d - 2 := fun h => hj1 (Fin.ext h)
          have hjne2 : j.1 ≠ d - 1 := fun h => hj2 (Fin.ext h)
          have hM0 : MP d b t r z0 j = 0 := by simp [MP, Ne.symm hj0, hjne1, hjne2]
          have hM1 : MP d b t r i1 j = 0 := by simp [MP, Ne.symm hj1, hjne1, hjne2]
          have hM2 : MP d b t r i2 j = 0 := by simp [MP, Ne.symm hj2, hjne1, hjne2]
          have hQ : QP d b r z0 j = 0 := by
            simp [QP, z0, Ne.symm hj0, hjne2]
          rw [hM0, hM1, hM2, hQ]
          ring
  · by_cases hilast : i.1 = d - 1
    · let i1 : Fin d := ⟨d - 2, by omega⟩
      let i2 : Fin d := ⟨d - 1, by omega⟩
      have hi_eq : i = i2 := Fin.ext hilast
      rw [hi_eq]
      have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hsum : (∑ l : Fin d, AP d b t r i2 l * MP d b t r l j) =
          -(KP * aP d b t r ^ (d - 2)) * MP d b t r i1 j +
            (qP d b t r + rP r * tP t * aP d b t r ^ (d - 3)) * MP d b t r i2 j := by
        have hsupp : ∀ l : Fin d, l ∉ ({i1, i2} : Finset (Fin d)) →
            AP d b t r i2 l * MP d b t r l j = 0 := fun l hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have hA : AP d b t r i2 l = 0 := by
            simp only [AP, XP, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.of_apply, smul_eq_mul, i2]
            have h1 : (⟨d - 1, by omega⟩ : Fin d) ≠ l := Ne.symm hl.2
            have h2 : l.1 ≠ d - 2 := fun h => hl.1 (Fin.ext h)
            have h3 : l.1 ≠ d - 1 := fun h => hl.2 (Fin.ext h)
            simp [h1, h2, h3, show ¬ d - 1 = 0 by omega]
          rw [hA, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ {i1, i2}) (fun l _ hl => hsupp l hl),
          Finset.sum_pair h12]
        have ha1 : AP d b t r i2 i1 = -(KP * aP d b t r ^ (d - 2)) := by
          simp [AP, XP, i1, i2, h12.symm]
        have ha2 : AP d b t r i2 i2 = qP d b t r + rP r * tP t * aP d b t r ^ (d - 3) := by
          simp [AP, XP, i2, show ¬ d - 1 = d - 2 by omega]
        rw [ha1, ha2]
      rw [hsum]
      by_cases hj1 : j = i1
      · subst hj1
        have hM1 : MP d b t r i1 i1 = -(KP * aP d b t r) := by simp [MP]
        have hM2 : MP d b t r i2 i1 = KP * tP t * bP b ^ (d - 2) := by
          simp [MP, i1, i2, h12.symm]
        have hQ : QP d b r i2 i1 = KP := by
          simp [QP, i1, i2, show d - 1 = d - 2 + 1 by omega]
        rw [hM1, hM2, hQ, hqadd]
        have hd1 : d - 1 = (d - 2) + 1 := by omega
        unfold pP DP
        rw [hd1, pow_succ]
        ring
      · by_cases hj2 : j = i2
        · subst hj2
          have hM1 : MP d b t r i1 i2 = -(rP r * tP t) := by
            have hlt : i1.1 < d - 1 := by dsimp [i1]; omega
            have hne : ¬ (i1.1 = d - 1 ∧ i2.1 = d - 2) := by dsimp [i1, i2]; omega
            simp [MP, i1, i2, h12, hlt, hne]
          have hM2 : MP d b t r i2 i2 = -(KP * aP d b t r) := by simp [MP]
          have hQ : QP d b r i2 i2 = -(KP * bP b) := by simp [QP]
          rw [hM1, hM2, hQ]
          have hd2 : d - 2 = (d - 3) + 1 := by omega
          have hsub : -(KP * aP d b t r ^ (d - 2)) * -(rP r * tP t) +
              (qP d b t r + rP r * tP t * aP d b t r ^ (d - 3)) * -(KP * aP d b t r) =
              -(KP * (aP d b t r * qP d b t r)) := by
            rw [hd2, pow_succ]
            ring
          rw [hsub, ← hbp]
          ring
        · have hjne1 : j.1 ≠ d - 2 := fun h => hj1 (Fin.ext h)
          have hjne2 : j.1 ≠ d - 1 := fun h => hj2 (Fin.ext h)
          have hM1 : MP d b t r i1 j = 0 := by simp [MP, Ne.symm hj1, hjne1, hjne2]
          have hM2 : MP d b t r i2 j = 0 := by simp [MP, Ne.symm hj2, hjne1, hjne2]
          have hQ : QP d b r i2 j = 0 := by
            simp [QP, i2, Ne.symm hj2, hjne2, show ¬ d - 1 = j.1 + 1 by omega,
              show ¬ d - 1 = 0 by omega]
          rw [hM1, hM2, hQ]
          ring
    · have himid : 0 < i.1 ∧ i.1 < d - 1 := by omega
      let im : Fin d := ⟨i.1 - 1, by omega⟩
      have him_ne : im ≠ i := fun h => by have := congrArg Fin.val h; dsimp [im] at this; omega
      have hsum : (∑ l : Fin d, AP d b t r i l * MP d b t r l j) =
          -(pdivP d b t r) * MP d b t r im j + qP d b t r * MP d b t r i j := by
        have hsupp : ∀ l : Fin d, l ∉ ({im, i} : Finset (Fin d)) →
            AP d b t r i l * MP d b t r l j = 0 := fun l hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have hA : AP d b t r i l = 0 := by
            simp only [AP, XP, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.of_apply, smul_eq_mul]
            have h1 : i ≠ l := Ne.symm hl.2
            have h2 : l.1 + 1 ≠ i.1 := fun h => hl.1 (Fin.ext (by dsimp [im]; omega))
            simp [h1, h2, hi0, hilast]
          rw [hA, zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ {im, i}) (fun l _ hl => hsupp l hl),
          Finset.sum_pair him_ne]
        have ha1 : AP d b t r i im = -(pdivP d b t r) := by
          simp [AP, XP, im, him_ne.symm, himid.1, himid.2, show i.1 - 1 + 1 = i.1 by omega]
        have ha2 : AP d b t r i i = qP d b t r := by
          simp [AP, XP, hi0, hilast]
        rw [ha1, ha2]
      rw [hsum]
      by_cases hjim : j = im
      · subst hjim
        have hM1 : MP d b t r im im = -(KP * aP d b t r) := by simp [MP]
        have hM2 : MP d b t r i im = 0 := by
          simp [MP, him_ne.symm, hilast, show im.1 ≠ d - 1 by dsimp [im]; omega]
        have hQ : QP d b r i im = KP := by
          simp [QP, him_ne.symm, show i.1 = im.1 + 1 by dsimp [im]; omega]
        rw [hM1, hM2, hQ, mul_zero, add_zero]
        linear_combination KP * hapdiv
      · by_cases hji : j = i
        · subst hji
          have hM1 : MP d b t r im j = 0 := by
            simp [MP, him_ne, show im.1 ≠ d - 1 by dsimp [im]; omega, hilast]
          have hM2 : MP d b t r j j = -(KP * aP d b t r) := by simp [MP]
          have hQ : QP d b r j j = -(KP * bP b) := by simp [QP]
          rw [hM1, hM2, hQ, mul_zero, zero_add]
          linear_combination -KP * hbp.symm
        · by_cases hjlast : j.1 = d - 1
          · have hne1 : im ≠ j := fun h => hjim h.symm
            have hne2 : i ≠ j := fun h => hji h.symm
            have hM1 : MP d b t r im j = -(rP r * tP t * bP b ^ (d - 2 - im.1)) := by
              simp [MP, hne1, hjlast, show im.1 < d - 1 by dsimp [im]; omega,
                show im.1 ≠ d - 1 by dsimp [im]; omega]
            have hM2 : MP d b t r i j = -(rP r * tP t * bP b ^ (d - 2 - i.1)) := by
              simp [MP, hne2, hjlast, himid.2, hilast]
            have hQ : QP d b r i j = 0 := by
              simp [QP, hne2, hi0, show ¬ i.1 = j.1 + 1 by omega]
            rw [hM1, hM2, hQ, mul_zero]
            have hexp : d - 2 - im.1 = (d - 2 - i.1) + 1 := by dsimp [im]; omega
            rw [hexp, pow_succ]
            linear_combination rP r * tP t * bP b ^ (d - 2 - i.1) * hbpdiv
          · have hM1 : MP d b t r im j = 0 := by
              simp [MP, Ne.symm hjim, hjlast, show im.1 ≠ d - 1 by dsimp [im]; omega]
            have hM2 : MP d b t r i j = 0 := by
              simp [MP, Ne.symm hji, hjlast, hilast]
            have hQ : QP d b r i j = 0 := by
              simp [QP, Ne.symm hji, hjlast, show ¬ i.1 = j.1 + 1 by
                intro h; exact hjim (Fin.ext (by dsimp [im]; omega))]
            rw [hM1, hM2, hQ]
            ring

private theorem AP_mul_BP (hd : 3 ≤ d) (hb : 1 ≤ b) :
    AP d b t r * BP d b t r = pP d b t r • (1 : Matrix (Fin d) (Fin d) PInt) := by
  have h1 : (AP d b t r * BP d b t r - pP d b t r • 1) * QP d b r = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, BP_mul_QP d b t r hd, AP_mul_MP d b t r hd,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have h2 := congrArg (· * (QP d b r).adjugate) h1
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.zero_mul] at h2
  refine Matrix.ext fun i j => ?_
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at hij
  exact sub_eq_zero.1 ((mul_eq_zero.1 hij).resolve_left (QP_det_ne_zero d b r hd hb))

private theorem eval_aP (k : ℕ) : (aP d b t r).eval (k : ℤ) = bpzA d b k t r := by
  simp [aP, KP, bP, tP, rP, bpzA]

private theorem eval_DP (k : ℕ) : (DP d b t).eval (k : ℤ) = bpzD d b k t := by
  simp [DP, KP, bP, tP, bpzD]

private theorem eval_pP (k : ℕ) : (pP d b t r).eval (k : ℤ) = bpzP d b k t r := by
  simp [pP, KP, tP, bpzP, eval_aP, eval_DP]

private theorem eval_qP (k : ℕ) : (qP d b t r).eval (k : ℤ) = bpzQ d b k t r := by
  simp [qP, KP, bP, tP, rP, bpzQ, eval_aP]

private theorem eval_pdivP (k : ℕ) : (pdivP d b t r).eval (k : ℤ) = bpzPdivA d b k t r := by
  simp [pdivP, KP, tP, bpzPdivA, eval_aP, eval_DP]

private theorem map_BP (k : ℕ) :
    (BP d b t r).map (Polynomial.evalRingHom (k : ℤ)) = bpzBMat d b k t r := by
  ext i j
  simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, BP, bpzBMat, Matrix.of_apply]
  split_ifs <;> simp [KP, bP, tP, rP, eval_DP]

private theorem map_AP (k : ℕ) :
    (AP d b t r).map (Polynomial.evalRingHom (k : ℤ)) = bpzAMat d b k t r := by
  ext i j
  simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, AP, XP, bpzAMat, bpzXMat,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul]
  congr 1
  · split_ifs <;> simp [eval_qP]
  · split_ifs <;> simp [KP, bP, tP, rP, eval_aP, eval_pdivP]

end PolyInv

/-- Exact determinant `det(B') = p'` for all `d ≥ 3, b ≥ 1, k, t, r ≥ 0`. -/
theorem bpzBMat_det {d b k t r : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) :
    (bpzBMat d b k t r).det = bpzP d b k t r := by
  rw [← map_BP d b t r k, ← eval_pP d b t r k, ← Polynomial.coe_evalRingHom]
  change ((RingHom.mapMatrix (Polynomial.evalRingHom (k : ℤ))) (BP d b t r)).det =
    (Polynomial.evalRingHom (k : ℤ)) (pP d b t r)
  rw [← RingHom.map_det, BP_det d b t r hd hb]

/-- Exact inverse relation `A' * B' = p' • 1` for all `d ≥ 3, b ≥ 1, k, t, r ≥ 0`. -/
theorem bpzAMat_mul_bpzBMat {d b k t r : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) :
    bpzAMat d b k t r * bpzBMat d b k t r = bpzP d b k t r • (1 : Matrix (Fin d) (Fin d) ℤ) := by
  have h := congrArg (Matrix.map · (Polynomial.evalRingHom (k : ℤ))) (AP_mul_BP d b t r hd hb)
  have hmul : (AP d b t r * BP d b t r).map (Polynomial.evalRingHom (k : ℤ)) =
      (AP d b t r).map (Polynomial.evalRingHom (k : ℤ)) *
        (BP d b t r).map (Polynomial.evalRingHom (k : ℤ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [hmul, map_AP, map_BP] at h
  rw [h]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom]
  split_ifs <;> simp [eval_pP]

end BPZProof

end GoodBox
