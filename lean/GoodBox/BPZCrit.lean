import GoodBox.BPZIndex

/-!
# Section 5, Lemma 5.1: `P_0`-matrix lattice criterion

Proves the diagonal-perturbation determinant expansion for real matrices, the sign-reversal
property of `P_0`-matrices, the `L_∞` minimum-distance lower bound for `A = q I_d + X`, and
Lemma 5.1 (`GoodBox.lem_p0_crit`).
-/

namespace GoodBox

namespace BPZProof

/-! ### Diagonal-perturbation determinant formula and `P_0` sign-reversal -/

/-- Determinant expansion `det(X + diag v) = ∑_T det(X_T) ∏_{i ∉ T} v_i`. -/
theorem det_add_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℝ) (v : α → ℝ) :
    (X + Matrix.diagonal v).det =
      ∑ T : Finset α, (X.submatrix (Subtype.val : T → α) Subtype.val).det * ∏ i ∈ Tᶜ, v i := by
  classical
  rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm α,
      (∏ i : α, (X + Matrix.diagonal v) (σ i) i) =
        ∑ T : Finset α, (∏ i ∈ T, X (σ i) i) * ∏ i ∈ Tᶜ, Matrix.diagonal v (σ i) i := by
    intro σ
    have h1 : (∏ i : α, (X + Matrix.diagonal v) (σ i) i) =
        ∏ i ∈ (Finset.univ : Finset α), (X (σ i) i + Matrix.diagonal v (σ i) i) := rfl
    rw [h1, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.compl_eq_univ_sdiff]
  simp_rw [hexp, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hdiag : ∀ σ : Equiv.Perm α,
      (∏ i ∈ Tᶜ, Matrix.diagonal v (σ i) i) =
        if ∀ i ∈ Tᶜ, σ i = i then ∏ i ∈ Tᶜ, v i else 0 := by
    intro σ
    split_ifs with hfix
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [hfix i hi, Matrix.diagonal_apply_eq]
    · push Not at hfix
      obtain ⟨i, hi, hne⟩ := hfix
      exact Finset.prod_eq_zero hi (Matrix.diagonal_apply_ne v hne)
  simp_rw [hdiag]
  have hfilter :
      (∑ σ : Equiv.Perm α,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ i ∈ T, X (σ i) i) * if ∀ i ∈ Tᶜ, σ i = i then ∏ i ∈ Tᶜ, v i else 0)) =
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => ∀ i ∈ Tᶜ, σ i = i),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i ∈ T, X (σ i) i) * ∏ i ∈ Tᶜ, v i := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hfilter]
  congr 1
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  symm
  refine Finset.sum_bij (fun (τ : Equiv.Perm T) _ => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (Finset.mem_compl.1 hi)
  · intro τ₁ _ τ₂ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hmem : ∀ i : α, σ i ∈ T ↔ i ∈ T := fun i => by
      constructor
      · intro h
        by_contra hi
        have hfix := hσ.2 i (Finset.mem_compl.2 hi)
        rw [hfix] at h
        exact hi h
      · intro hi
        by_contra h
        have hfix := hσ.2 (σ i) (Finset.mem_compl.2 h)
        exact h ((σ.injective hfix).symm ▸ hi)
    refine ⟨σ.subtypePerm hmem, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i ∈ T
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]; rfl
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
      exact (hσ.2 i (Finset.mem_compl.2 hi)).symm
  · intro τ _
    rw [Equiv.Perm.sign_ofSubtype]
    congr 1
    rw [← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun i _ => ?_
    change X (τ i).1 i.1 = X (Equiv.Perm.ofSubtype τ i.1) i.1
    rw [Equiv.Perm.ofSubtype_apply_of_mem τ i.2]

/-- Sign-reversal property of `P_0`-matrices: every nonzero vector `y` has a coordinate with
`y_i ≠ 0` and `y_i (X y)_i ≥ 0`. -/
theorem p0_sign_nonneg {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsP0Matrix X)
    {y : Fin d → ℝ} (hy : y ≠ 0) :
    ∃ i : Fin d, y i ≠ 0 ∧ 0 ≤ y i * (X.mulVec y) i := by
  classical
  by_contra hneg
  push Not at hneg
  let S : Finset (Fin d) := Finset.univ.filter fun j => y j ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hy
    ext j
    by_contra hj
    have : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    rw [hemp] at this
    exact Finset.notMem_empty j this
  let v : S → ℝ := fun j => -(X.mulVec y j.1) / y j.1
  have hv_pos : ∀ j : S, 0 < v j := fun j => by
    have hj : y j.1 ≠ 0 := (Finset.mem_filter.1 j.2).2
    have hlt : y j.1 * (X.mulVec y) j.1 < 0 := hneg j.1 hj
    have hsq : 0 < y j.1 ^ 2 := sq_pos_of_ne_zero hj
    have heq : v j = -(y j.1 * (X.mulVec y) j.1) / (y j.1 ^ 2) := by
      dsimp only [v]; field_simp [hj]
    rw [heq]
    exact div_pos (neg_pos.2 hlt) hsq
  let XS : Matrix S S ℝ := X.submatrix Subtype.val Subtype.val
  let yS : S → ℝ := fun j => y j.1
  have hmul0 : (XS + Matrix.diagonal v).mulVec yS = 0 := by
    ext i
    have hi : y i.1 ≠ 0 := (Finset.mem_filter.1 i.2).2
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal]
    have hXS : XS.mulVec yS i = X.mulVec y i.1 := by
      change (∑ j : S, X i.1 j.1 * y j.1) = ∑ j : Fin d, X i.1 j * y j
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => X i.1 j * y j)]
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      have hyj : y j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
      rw [hyj, mul_zero]
    rw [hXS]
    dsimp only [v, yS]
    field_simp [hi]
    ring
  have hdet0 : (XS + Matrix.diagonal v).det = 0 := by
    have h1 : ((XS + Matrix.diagonal v).det) • yS = 0 := by
      have h2 := congrArg (XS + Matrix.diagonal v).adjugate.mulVec hmul0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h2
      exact h2
    obtain ⟨j₀, hj₀⟩ := hSne
    have h2 := congrFun h1 ⟨j₀, hj₀⟩
    have hy0 : yS ⟨j₀, hj₀⟩ ≠ 0 := (Finset.mem_filter.1 hj₀).2
    exact (mul_eq_zero.1 h2).resolve_right hy0
  have hdet_pos : 0 < (XS + Matrix.diagonal v).det := by
    rw [det_add_diagonal]
    have hnonneg : ∀ T : Finset S,
        0 ≤ (XS.submatrix (Subtype.val : T → S) Subtype.val).det * ∏ j ∈ Tᶜ, v j := by
      intro T
      refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ => (hv_pos j).le)
      let T' : Finset (Fin d) := T.map ⟨Subtype.val, Subtype.val_injective⟩
      let e : T ≃ T' :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
          invFun := fun z =>
            let hz := Finset.mem_map.1 z.2
            ⟨⟨z.1, hz.choose_spec.2 ▸ hz.choose.2⟩, by
              have hval : hz.choose = ⟨z.1, hz.choose_spec.2 ▸ hz.choose.2⟩ :=
                Subtype.ext hz.choose_spec.2
              rw [← hval]; exact hz.choose_spec.1⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun z => Subtype.ext rfl }
      have hsub : XS.submatrix (Subtype.val : T → S) Subtype.val =
          Matrix.reindex e.symm e.symm (X.submatrix (Subtype.val : T' → Fin d) Subtype.val) := by
        ext a b; rfl
      rw [hsub, Matrix.det_reindex_self]
      exact hX T'
    have hempty : 0 < (XS.submatrix (Subtype.val : (∅ : Finset S) → S) Subtype.val).det *
        ∏ j ∈ (∅ : Finset S)ᶜ, v j := by
      have h1 : (XS.submatrix (Subtype.val : (∅ : Finset S) → S) Subtype.val).det = 1 :=
        Matrix.det_isEmpty
      rw [h1, one_mul, Finset.compl_empty]
      exact Finset.prod_pos fun j _ => hv_pos j
    exact lt_of_lt_of_le hempty
      (Finset.single_le_sum (fun T _ => hnonneg T) (Finset.mem_univ (∅ : Finset S)))
  exact hdet_pos.ne' hdet0

/-- `L_∞` minimum distance lower bound from the `P_0` condition on `A - q I`. -/
theorem latticeMinDistGe_of_p0 {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {q : ℕ}
    (hP0 : IsP0Matrix (A.map (Int.cast : ℤ → ℝ) - (q : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    LatticeMinDistGe A q := by
  intro y hy
  let yr : Fin d → ℝ := fun i => (y i : ℝ)
  have hyr : yr ≠ 0 := fun h => hy (funext fun i => Int.cast_eq_zero.1 (congrFun h i))
  obtain ⟨i, hyi, hsign⟩ := p0_sign_nonneg hP0 hyr
  have hyi_int : y i ≠ 0 := fun h => hyi (by simp [yr, h])
  have hge1 : (1 : ℝ) ≤ |yr i| := by
    dsimp only [yr]
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hyi_int
  have hmul_eq : ((A.map (Int.cast : ℤ → ℝ)).mulVec yr) i =
      ((A.map (Int.cast : ℤ → ℝ) - (q : ℝ) • 1).mulVec yr) i + (q : ℝ) * yr i := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have habs : (q : ℝ) * |yr i| ≤ |((A.map (Int.cast : ℤ → ℝ)).mulVec yr) i| := by
    rw [hmul_eq]
    set x := ((A.map (Int.cast : ℤ → ℝ) - (q : ℝ) • 1).mulVec yr) i
    rcases lt_or_gt_of_ne hyi with hlt | hgt
    · have hx : x ≤ 0 := nonpos_of_mul_nonneg_right hsign hlt
      have hsum : x + (q : ℝ) * yr i ≤ (q : ℝ) * yr i := by linarith
      have hqyr : (q : ℝ) * yr i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) hlt.le
      rw [abs_of_neg hlt, abs_of_nonpos (hsum.trans hqyr)]
      linarith
    · have hx : 0 ≤ x := nonneg_of_mul_nonneg_right hsign hgt
      have hqyr : 0 ≤ (q : ℝ) * yr i := mul_nonneg (Nat.cast_nonneg q) hgt.le
      rw [abs_of_pos hgt, abs_of_nonneg (by linarith)]
      linarith
  have hqle : (q : ℝ) ≤ (q : ℝ) * |yr i| := by
    calc (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) * |yr i| := mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg q)
  exact (hqle.trans habs).trans (norm_le_pi_norm ((A.map (Int.cast : ℤ → ℝ)).mulVec yr) i)

/-! ### Circular distance and centered representative mod `p` -/

theorem circDist_sub_zero (p : ℕ) (a b : ZMod p) :
    circDist p a b = circDist p (a - b) 0 := by
  unfold circDist
  simp [sub_zero, zero_sub, neg_sub]

theorem exists_centered_rep {p : ℕ} (hp : 1 ≤ p) (w : ZMod p) :
    ∃ v : ℤ, (v : ZMod p) = w ∧ v.natAbs = circDist p w 0 := by
  have : NeZero p := ⟨by omega⟩
  unfold circDist
  rw [sub_zero, zero_sub]
  by_cases h0 : w = 0
  · subst h0
    refine ⟨0, by simp, ?_⟩
    simp
  · have hlt : w.val < p := ZMod.val_lt w
    have hneg_val : (-w).val = p - w.val := by rw [ZMod.neg_val, ite_eq_right h0]
    rw [hneg_val]
    by_cases hle : w.val ≤ p - w.val
    · refine ⟨(w.val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_⟩
      rw [Int.natAbs_natCast, min_eq_left hle]
    · refine ⟨-((p - w.val : ℕ) : ℤ), ?_, ?_⟩
      · rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub,
          neg_neg, ZMod.natCast_zmod_val]
      · rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge hle)]

end BPZProof

/-! ### Lemma 5.1 (`lem:p0-crit`) -/

/-- `P_0`-matrix lattice criterion for the `L_∞` minimum distance and subgroup independence number. -/
theorem lem_p0_crit : stmt_lem_p0_crit := by
  intro d A B p q _ hp hq _ hAB hBdet hP0
  have hmin : LatticeMinDistGe A q := BPZProof.latticeMinDistGe_of_p0 hP0
  refine ⟨hmin, ?_⟩
  have : NeZero p := ⟨by omega⟩
  have hpZ : (p : ℤ) ≠ 0 := by omega
  have hBA : B * A = (p : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) :=
    BPZProof.mul_comm_of_mul_eq_smul_one hpZ hAB
  let φ : (Fin d → ℤ) →+ (Fin d → ZMod p) :=
    { toFun := fun y i => ((A.mulVec y i : ℤ) : ZMod p)
      map_zero' := by ext i; simp
      map_add' := fun y z => by ext i; simp [Matrix.mulVec_add] }
  let H : AddSubgroup (Fin d → ZMod p) := φ.range
  have hker : φ.ker = BPZProof.colSubgrp B := by
    ext y
    rw [AddMonoidHom.mem_ker, BPZProof.mem_colSubgrp]
    constructor
    · intro hy
      have hdvd : ∀ i : Fin d, (p : ℤ) ∣ A.mulVec y i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (A.mulVec y i) p).1 (congrFun hy i)
      let z : Fin d → ℤ := fun i => A.mulVec y i / (p : ℤ)
      have hAz : A.mulVec y = (p : ℤ) • z := by
        ext i
        change A.mulVec y i = (p : ℤ) * (A.mulVec y i / (p : ℤ))
        exact (Int.mul_ediv_cancel' (hdvd i)).symm
      refine ⟨z, ?_⟩
      have h1 := congrArg B.mulVec hAz
      rw [Matrix.mulVec_mulVec, hBA, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      ext i
      exact mul_left_cancel₀ hpZ (congrFun h1 i).symm
    · rintro ⟨z, rfl⟩
      ext i
      change (((A.mulVec (B.mulVec z)) i : ℤ) : ZMod p) = 0
      rw [Matrix.mulVec_mulVec, hAB, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp
  have hcardH : Nat.card H = p := by
    have e1 := (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    have e2 := (QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv
    rw [← Nat.card_congr e1, Nat.card_congr e2,
      BPZProof.card_quotient_colSubgrp B (by rw [hBdet]; exact hpZ), hBdet]
    exact Int.natAbs_natCast p
  classical
  let S : Finset (Fin d → ZMod p) := Finset.univ.filter fun u => u ∈ H
  have hSset : (S : Set (Fin d → ZMod p)) = (H : Set (Fin d → ZMod p)) := by
    ext u; simp [S]
  have hScard : S.card = p := by
    have h1 : S.card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1, hcardH]
  have hSindep : (strongPow (fracGraph p q) d).IsIndepSet (S : Set (Fin d → ZMod p)) := by
    intro u hu v hv huv hadj
    rw [hSset] at hu hv
    have hwH : u - v ∈ H := H.sub_mem hu hv
    have hwne : u - v ≠ 0 := sub_ne_zero.2 huv
    obtain ⟨y, hy⟩ := hwH
    have hrep : ∀ i : Fin d,
        ∃ r : ℤ, (r : ZMod p) = (u - v) i ∧ r.natAbs = circDist p ((u - v) i) 0 :=
      fun i => BPZProof.exists_centered_rep hp ((u - v) i)
    let r : Fin d → ℤ := fun i => (hrep i).choose
    have hr_mod : ∀ i, (r i : ZMod p) = (u - v) i := fun i => (hrep i).choose_spec.1
    have hr_abs : ∀ i, (r i).natAbs = circDist p ((u - v) i) 0 := fun i => (hrep i).choose_spec.2
    have hdvd : ∀ i : Fin d, (p : ℤ) ∣ A.mulVec y i - r i := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_
      rw [Int.cast_sub, hr_mod i]
      have hi : ((A.mulVec y i : ℤ) : ZMod p) = (u - v) i := congrFun hy i
      rw [hi, sub_self]
    let m : Fin d → ℤ := fun i => (A.mulVec y i - r i) / (p : ℤ)
    let y' : Fin d → ℤ := y - B.mulVec m
    have hAy' : A.mulVec y' = r := by
      ext i
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, hAB, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      have hm : (p : ℤ) * m i = A.mulVec y i - r i := Int.mul_ediv_cancel' (hdvd i)
      linarith
    have hy'ne : y' ≠ 0 := fun h0 => by
      apply hwne
      ext i
      have hri : r i = 0 := by rw [← congrFun hAy' i, h0, Matrix.mulVec_zero]; rfl
      rw [← hr_mod i, hri]; simp
    have hnorm := hmin y' hy'ne
    have hmul_real : (A.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (y' i : ℝ)) =
        fun i => (r i : ℝ) := by
      ext i
      rw [← congrFun hAy' i]
      simp [Matrix.mulVec, dotProduct]
    rw [hmul_real] at hnorm
    have hlt : ∀ i : Fin d, ‖(r i : ℝ)‖ < (q : ℝ) := fun i => by
      have hi : circDist p (u i) (v i) < q := by
        rcases hadj.2 i with heq | hfi
        · rw [heq]; unfold circDist; simp; omega
        · exact hfi.2
      rw [BPZProof.circDist_sub_zero] at hi
      have h2 : ‖(r i : ℝ)‖ = ((r i).natAbs : ℝ) := by
        rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h2, hr_abs i]
      exact_mod_cast hi
    have hmax : ‖(fun i : Fin d => (r i : ℝ))‖ < (q : ℝ) := by
      rw [pi_norm_lt_iff (by positivity)]
      exact hlt
    exact not_lt_of_ge hnorm hmax
  have hbdd : BddAbove {n : ℕ | ∃ H' : AddSubgroup (Fin d → ZMod p),
      ∃ S' : Finset (Fin d → ZMod p),
        (S' : Set (Fin d → ZMod p)) = (H' : Set (Fin d → ZMod p)) ∧ S'.card = n ∧
        (strongPow (fracGraph p q) d).IsIndepSet (S' : Set (Fin d → ZMod p))} :=
    ⟨Fintype.card (Fin d → ZMod p), by
      rintro n ⟨_, S', _, rfl, _⟩
      exact S'.card_le_univ⟩
  exact le_csSup hbdd ⟨H, S, hSset, hScard, hSindep⟩

end GoodBox
