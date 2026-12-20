import GoodBox.BPZPoly

/-!
# Section 5, Theorem 5.2 (part 2): all `2^d` principal minors of `X'`

Computes the determinant of every principal submatrix `(bpzXMat d b k t r).submatrix Subtype.val
Subtype.val` for `S : Finset (Fin d)` via the Leibniz expansion and sparsity digraph of `X'`,
showing that the only nonzero principal minors occur at `∅`, `{d - 1}`, `univ.erase (d - 1)`,
and `univ`, and deduces that `X'` is a `P_0`-matrix.
-/

namespace GoodBox

namespace BPZProof

section XMinors

variable {d b k t r : ℕ}

/-- Permutations on `S ⊆ Fin d` whose entries in `bpzXMat` are all nonzero must satisfy
`(σ j).1 = j.1 + 1` on `{0, …, d - 3}`, `(σ (d - 2)).1 ∈ {0, d - 1}`, and
`(σ (d - 1)).1 ∈ {0, d - 1}`. -/
private theorem xmat_nz_step (hd : 3 ≤ d) {S : Finset (Fin d)} {σ : Equiv.Perm S}
    (hnz : ∀ j : S, bpzXMat d b k t r (σ j).1 j.1 ≠ 0) (j : S) :
    (j.1.1 < d - 2 ∧ (σ j).1.1 = j.1.1 + 1) ∨
      (j.1.1 = d - 2 ∧ ((σ j).1.1 = 0 ∨ (σ j).1.1 = d - 1)) ∨
      (j.1.1 = d - 1 ∧ ((σ j).1.1 = 0 ∨ (σ j).1.1 = d - 1)) := by
  have hj := hnz j
  simp only [bpzXMat, Matrix.of_apply] at hj
  split_ifs at hj with h1 h2 h3 h4 h5
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h2.2, Or.inr h2.1⟩)
  · exact Or.inr (Or.inr ⟨h3.2, Or.inr h3.1⟩)
  · exact Or.inr (Or.inl ⟨h4.2, Or.inl h4.1⟩)
  · exact Or.inr (Or.inr ⟨h5.2, Or.inl h5.1⟩)
  · exact (hj rfl).elim

/-- If `σ : Perm S` has all `bpzXMat (σ j) j ≠ 0` and `S` contains some element `< d - 1`,
then `S` contains every element `< d - 1` and `σ` sends `m ↦ m + 1` for `m < d - 2`. -/
private theorem xmat_perm_contains_init (hd : 3 ≤ d) {S : Finset (Fin d)} {σ : Equiv.Perm S}
    (hnz : ∀ j : S, bpzXMat d b k t r (σ j).1 j.1 ≠ 0)
    (hex : ∃ j : Fin d, j ∈ S ∧ j.1 < d - 1) :
    (∀ m : ℕ, ∀ hm : m < d - 1, (⟨m, by omega⟩ : Fin d) ∈ S) ∧
    (∀ j : S, j.1.1 < d - 2 → (σ j).1.1 = j.1.1 + 1) := by
  have hstep : ∀ j : S, j.1.1 < d - 2 → (σ j).1.1 = j.1.1 + 1 := fun j hj => by
    rcases xmat_nz_step hd hnz j with ⟨_, heq⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact heq
    · omega
    · omega
  -- Backward closure: if `0 < m < d - 1` and `m ∈ S`, then `m - 1 ∈ S`.
  have hback : ∀ m : ℕ, ∀ hm : 0 < m ∧ m < d - 1, (⟨m, by omega⟩ : Fin d) ∈ S →
      (⟨m - 1, by omega⟩ : Fin d) ∈ S := by
    intro m hm hmS
    let x : S := ⟨⟨m, by omega⟩, hmS⟩
    let prev : S := σ.symm x
    have hσp : (σ prev).1.1 = m := by simp [prev, x]
    rcases xmat_nz_step hd hnz prev with ⟨_, heq⟩ | ⟨_, h0 | hlast⟩ | ⟨_, h0 | hlast⟩
    · have hpv : prev.1 = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hpv]; exact prev.2
    · omega
    · omega
    · omega
    · omega
  -- Forward closure: if `m < d - 2` and `m ∈ S`, then `m + 1 ∈ S`.
  have hfwd : ∀ m : ℕ, ∀ hm : m < d - 2, (⟨m, by omega⟩ : Fin d) ∈ S →
      (⟨m + 1, by omega⟩ : Fin d) ∈ S := by
    intro m hm hmS
    let x : S := ⟨⟨m, by omega⟩, hmS⟩
    have h1 := hstep x hm
    have hv : (σ x).1 = ⟨m + 1, by omega⟩ := Fin.ext h1
    rw [← hv]; exact (σ x).2
  -- Reach `0 ∈ S` from `hex` by descending induction.
  have h0S : (⟨0, by omega⟩ : Fin d) ∈ S := by
    obtain ⟨j, hjS, hjlt⟩ := hex
    suffices hdesc : ∀ k : ℕ, ∀ hk : k < d - 1, (⟨k, by omega⟩ : Fin d) ∈ S →
        (⟨0, by omega⟩ : Fin d) ∈ S from hdesc j.1 hjlt hjS
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro hk hmem
      exact ih (by omega) (hback (k + 1) ⟨by omega, hk⟩ hmem)
  -- Climb from `0 ∈ S` to every `m < d - 1`.
  refine ⟨fun m => ?_, hstep⟩
  induction m with
  | zero => intro _; exact h0S
  | succ m ih =>
    intro hm
    exact hfwd m (by omega) (ih (by omega))

/-- For `S = univ.erase (d - 1)`, the unique permutation with nonzero `X'` product is the
`(d - 1)`-cycle `0 ↦ 1 ↦ ⋯ ↦ d - 2 ↦ 0`. -/
private theorem det_xmat_erase_last (hd : 3 ≤ d) :
    let last : Fin d := ⟨d - 1, by omega⟩
    let S : Finset (Fin d) := Finset.univ.erase last
    ((bpzXMat d b k t r).submatrix (Subtype.val : S → Fin d) Subtype.val).det =
      (r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) *
        (bpzPdivA d b k t r) ^ (d - 2) * (bpzA d b k t r) ^ (d - 3) := by
  classical
  intro last S
  let e : Fin (d - 1) ≃ S :=
    { toFun := fun i => ⟨⟨i.1, by omega⟩, Finset.mem_erase.2 ⟨by
        intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩⟩
      invFun := fun x => ⟨x.1.1, by
        have hne : x.1 ≠ last := (Finset.mem_erase.1 x.2).1
        have hv : x.1.1 ≠ d - 1 := fun h => hne (Fin.ext h)
        omega⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  let cycS : Equiv.Perm S := e.permCongr (finShift (d - 1) (by omega))
  have hcycS_lt : ∀ j : S, j.1.1 < d - 2 → (cycS j).1.1 = j.1.1 + 1 := fun j hj => by
    change (finShift (d - 1) (by omega) (e.symm j)).1 = j.1.1 + 1
    exact finShift_apply_lt (by omega) (by dsimp [e]; omega)
  have hcycS_last : ∀ j : S, j.1.1 = d - 2 → (cycS j).1.1 = 0 := fun j hj => by
    change (finShift (d - 1) (by omega) (e.symm j)).1 = 0
    exact finShift_apply_last (by omega) (by dsimp [e]; omega)
  have hsign : Equiv.Perm.sign cycS = (-1 : ℤˣ) ^ (d - 2) := by
    rw [Equiv.Perm.sign_permCongr, sign_finShift (d - 1) (by omega)]
    congr 1
  rw [Matrix.det_apply]
  simp only [Matrix.submatrix_apply]
  have hsupp : ∀ σ : Equiv.Perm S, σ ≠ cycS →
      Equiv.Perm.sign σ • ∏ j : S, bpzXMat d b k t r (σ j).1 j.1 = 0 := by
    intro σ hne
    suffices h0 : (∏ j : S, bpzXMat d b k t r (σ j).1 j.1) = 0 by rw [h0, smul_zero]
    by_contra hp
    have hnz : ∀ j : S, bpzXMat d b k t r (σ j).1 j.1 ≠ 0 := fun j hj =>
      hp (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    apply hne
    ext j
    have hjlt : j.1.1 < d - 1 := by
      have h1 : j.1 ≠ last := (Finset.mem_erase.1 j.2).1
      have h2 : j.1.1 ≠ d - 1 := fun h => h1 (Fin.ext h)
      omega
    rcases xmat_nz_step hd hnz j with ⟨hlt, heq⟩ | ⟨h2, h0 | hlast⟩ | ⟨h3, _⟩
    · rw [heq, hcycS_lt j hlt]
    · rw [h0, hcycS_last j h2]
    · exfalso
      have hne' : (σ j).1 ≠ last := (Finset.mem_erase.1 (σ j).2).1
      exact hne' (Fin.ext hlast)
    · omega
  rw [Finset.sum_eq_single cycS (fun σ _ hne => hsupp σ hne) (fun h => (h (Finset.mem_univ _)).elim)]
  rw [hsign, Units.smul_def, zsmul_eq_mul]
  let i1 : S := ⟨⟨d - 2, by omega⟩, Finset.mem_erase.2 ⟨by
    intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i1)]
  have hi1_val : bpzXMat d b k t r (cycS i1).1 i1.1 =
      (r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (d - 3) := by
    have hc : (cycS i1).1.1 = 0 := hcycS_last i1 rfl
    have hi : i1.1.1 = d - 2 := rfl
    simp [bpzXMat, hc, hi, show ¬ (0 : ℕ) = d - 1 by omega]
  have hrest : (∏ j ∈ Finset.univ.erase i1, bpzXMat d b k t r (cycS j).1 j.1) =
      (-(bpzPdivA d b k t r)) ^ (d - 2) := by
    have hterm : ∀ j ∈ Finset.univ.erase i1,
        bpzXMat d b k t r (cycS j).1 j.1 = -(bpzPdivA d b k t r) := fun j hj => by
      have hne1 : j ≠ i1 := Finset.ne_of_mem_erase hj
      have hnel : j.1 ≠ last := (Finset.mem_erase.1 j.2).1
      have hjlt : j.1.1 < d - 2 := by
        have h1 : j.1.1 ≠ d - 2 := fun h => hne1 (Subtype.ext (Fin.ext h))
        have h2 : j.1.1 ≠ d - 1 := fun h => hnel (Fin.ext h)
        omega
      have hc : (cycS j).1.1 = j.1.1 + 1 := hcycS_lt j hjlt
      simp only [bpzXMat, Matrix.of_apply]
      rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [hi1_val, hrest]
  have hsignZ : ((((-1 : ℤˣ) ^ (d - 2) : ℤˣ) : ℤ)) = (-1 : ℤ) ^ (d - 2) := by push_cast; rfl
  rw [hsignZ, neg_eq_neg_one_mul (bpzPdivA d b k t r), mul_pow]
  have hsq : (-1 : ℤ) ^ (d - 2) * (-1 : ℤ) ^ (d - 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℤ) ^ (d - 2) * ((r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (d - 3) *
        ((-1 : ℤ) ^ (d - 2) * (bpzPdivA d b k t r) ^ (d - 2)))
      = ((-1 : ℤ) ^ (d - 2) * (-1 : ℤ) ^ (d - 2)) *
          ((r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) * (bpzPdivA d b k t r) ^ (d - 2) *
            (bpzA d b k t r) ^ (d - 3)) := by ring
    _ = _ := by rw [hsq, one_mul]

/-- Full determinant `det(X')` on `Finset.univ`: sum over the two cycle covers
`{C_{d-1}, (d - 1)}` and `{C_d}`. -/
private theorem det_xmat_univ (hd : 3 ≤ d) :
    let U : Finset (Fin d) := Finset.univ
    ((bpzXMat d b k t r).submatrix (Subtype.val : U → Fin d) Subtype.val).det =
      (r : ℤ) * (bpzPdivA d b k t r) ^ (d - 2) *
        ((r : ℤ) * (t : ℤ) ^ 2 * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (2 * d - 6) +
          (k : ℤ) * (bpzA d b k t r) ^ (2 * d - 4)) := by
  classical
  intro U
  let eU : U ≃ Fin d :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub : (bpzXMat d b k t r).submatrix (Subtype.val : U → Fin d) Subtype.val =
      Matrix.reindex eU.symm eU.symm (bpzXMat d b k t r) := by
    ext a b; rfl
  rw [hsub, Matrix.det_reindex_self, Matrix.det_apply]
  let last : Fin d := ⟨d - 1, by omega⟩
  let i1 : Fin d := ⟨d - 2, by omega⟩
  have h12 : i1 ≠ last := fun h => by have := congrArg Fin.val h; dsimp [i1, last] at this; omega
  let cycD : Equiv.Perm (Fin d) := finShift d (by omega)
  let S : Finset (Fin d) := Finset.univ.erase last
  let eS : Fin (d - 1) ≃ S :=
    { toFun := fun i => ⟨⟨i.1, by omega⟩, Finset.mem_erase.2 ⟨by
        intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩⟩
      invFun := fun x => ⟨x.1.1, by
        have hne : x.1 ≠ last := (Finset.mem_erase.1 x.2).1
        have hv : x.1.1 ≠ d - 1 := fun h => hne (Fin.ext h)
        omega⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  let cyc1 : Equiv.Perm (Fin d) := Equiv.Perm.ofSubtype (eS.permCongr (finShift (d - 1) (by omega)))
  have hcyc1_last : cyc1 last = last :=
    Equiv.Perm.ofSubtype_apply_of_not_mem _ (Finset.notMem_erase last Finset.univ)
  have hcyc1_i1 : (cyc1 i1).1 = 0 := by
    have hi1S : i1 ∈ S := Finset.mem_erase.2 ⟨h12, Finset.mem_univ i1⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi1S]
    change (finShift (d - 1) (by omega) (eS.symm ⟨i1, hi1S⟩)).1 = 0
    exact finShift_apply_last (by omega) (by dsimp [eS, i1]; omega)
  have hcyc1_lt : ∀ j : Fin d, j.1 < d - 2 → (cyc1 j).1 = j.1 + 1 := fun j hj => by
    have hjS : j ∈ S := Finset.mem_erase.2 ⟨by
      intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ j⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hjS]
    change (finShift (d - 1) (by omega) (eS.symm ⟨j, hjS⟩)).1 = j.1 + 1
    exact finShift_apply_lt (by omega) (by dsimp [eS]; omega)
  have hcyc_ne : cyc1 ≠ cycD := fun h => by
    have h0 := congrFun (congrArg DFunLike.coe h) last
    have hv := congrArg Fin.val h0
    rw [hcyc1_last, finShift_apply_last (by omega : 1 ≤ d) rfl] at hv
    dsimp [last] at hv; omega
  have hsupp : ∀ σ : Equiv.Perm (Fin d), σ ∉ ({cyc1, cycD} : Finset (Equiv.Perm (Fin d))) →
      Equiv.Perm.sign σ • ∏ j : Fin d, bpzXMat d b k t r (σ j) j = 0 := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    suffices h0 : (∏ j : Fin d, bpzXMat d b k t r (σ j) j) = 0 by rw [h0, smul_zero]
    by_contra hp
    have hnz : ∀ j : Fin d, bpzXMat d b k t r (σ j) j ≠ 0 := fun j hj =>
      hp (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    let σU : Equiv.Perm U := eU.symm.permCongr σ
    have hnzU : ∀ j : U, bpzXMat d b k t r (σU j).1 j.1 ≠ 0 :=
      fun j => hnz j.1
    have hlt_step : ∀ j : Fin d, j.1 < d - 2 → (σ j).1 = j.1 + 1 := fun j hj => by
      rcases xmat_nz_step hd hnzU ⟨j, Finset.mem_univ j⟩ with ⟨_, heq⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact heq
      · dsimp at h2; omega
      · dsimp at h3; omega
    have hi1_step : (σ i1).1 = 0 ∨ (σ i1).1 = d - 1 := by
      rcases xmat_nz_step hd hnzU ⟨i1, Finset.mem_univ i1⟩ with ⟨h1, _⟩ | ⟨_, hc⟩ | ⟨h3, _⟩
      · dsimp [i1] at h1; omega
      · exact hc
      · dsimp [i1] at h3; omega
    have hlast_step : (σ last).1 = 0 ∨ (σ last).1 = d - 1 := by
      rcases xmat_nz_step hd hnzU ⟨last, Finset.mem_univ last⟩ with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hc⟩
      · dsimp [last] at h1; omega
      · dsimp [last] at h2; omega
      · exact hc
    rcases hi1_step with h0 | hlast
    · rcases hlast_step with h0' | hlast'
      · exact h12 (σ.injective (Fin.ext (h0.trans h0'.symm)))
      · apply hσ.1
        ext j
        by_cases hj : j.1 < d - 2
        · rw [hlt_step j hj, hcyc1_lt j hj]
        · by_cases hj1 : j = i1
          · subst hj1; rw [h0, hcyc1_i1]
          · have hjl : j = last := Fin.ext (by
              have : j.1 ≠ d - 2 := fun h => hj1 (Fin.ext h); dsimp [last]; omega)
            subst hjl; rw [hlast', hcyc1_last]
    · rcases hlast_step with h0' | hlast'
      · apply hσ.2
        ext j
        by_cases hj : j.1 < d - 2
        · rw [hlt_step j hj, finShift_apply_lt (by omega) (by omega)]
        · by_cases hj1 : j = i1
          · subst hj1; rw [hlast, finShift_apply_lt (by omega) (by dsimp [i1]; omega)]
            dsimp [i1]; omega
          · have hjl : j = last := Fin.ext (by
              have : j.1 ≠ d - 2 := fun h => hj1 (Fin.ext h); dsimp [last]; omega)
            subst hjl; rw [h0', finShift_apply_last (by omega) rfl]
      · exact h12 (σ.injective (Fin.ext (hlast.trans hlast'.symm)))
  rw [← Finset.sum_subset (Finset.subset_univ {cyc1, cycD}) (fun σ _ hσ => hsupp σ hσ),
    Finset.sum_pair hcyc_ne]
  have hterm1 : Equiv.Perm.sign cyc1 • ∏ j : Fin d, bpzXMat d b k t r (cyc1 j) j =
      (r : ℤ) * (bpzPdivA d b k t r) ^ (d - 2) *
        ((r : ℤ) * (t : ℤ) ^ 2 * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (2 * d - 6)) := by
    have hsign1 : Equiv.Perm.sign cyc1 = (-1 : ℤˣ) ^ (d - 2) := by
      dsimp only [cyc1]
      rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr, sign_finShift (d - 1) (by omega)]
      congr 1
    rw [hsign1, Units.smul_def, zsmul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ last),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h12, Finset.mem_univ i1⟩)]
    have hlast_e : bpzXMat d b k t r (cyc1 last) last =
        (r : ℤ) * (t : ℤ) * (bpzA d b k t r) ^ (d - 3) := by
      rw [hcyc1_last]
      simp [bpzXMat, last, show ¬ d - 1 = d - 2 by omega]
    have hi1_e : bpzXMat d b k t r (cyc1 i1) i1 =
        (r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (d - 3) := by
      simp [bpzXMat, hcyc1_i1, i1, show ¬ (0 : ℕ) = d - 1 by omega]
    have hrest : (∏ j ∈ (Finset.univ.erase last).erase i1, bpzXMat d b k t r (cyc1 j) j) =
        (-(bpzPdivA d b k t r)) ^ (d - 2) := by
      have ht : ∀ j ∈ (Finset.univ.erase last).erase i1,
          bpzXMat d b k t r (cyc1 j) j = -(bpzPdivA d b k t r) := fun j hj => by
        have hne1 : j ≠ i1 := Finset.ne_of_mem_erase hj
        have hnel : j ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hjlt : j.1 < d - 2 := by
          have h1 : j.1 ≠ d - 2 := fun h => hne1 (Fin.ext h)
          have h2 : j.1 ≠ d - 1 := fun h => hnel (Fin.ext h)
          omega
        have hc := hcyc1_lt j hjlt
        simp only [bpzXMat, Matrix.of_apply]
        rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
      rw [Finset.prod_congr rfl ht, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
      congr 1
    rw [hlast_e, hi1_e, hrest]
    have hsignZ : ((((-1 : ℤˣ) ^ (d - 2) : ℤˣ) : ℤ)) = (-1 : ℤ) ^ (d - 2) := by push_cast; rfl
    rw [hsignZ, neg_eq_neg_one_mul (bpzPdivA d b k t r), mul_pow]
    have hsq : (-1 : ℤ) ^ (d - 2) * (-1 : ℤ) ^ (d - 2) = 1 := by rw [← mul_pow]; norm_num
    have hexp : (bpzA d b k t r) ^ (2 * d - 6) = (bpzA d b k t r) ^ (d - 3) * (bpzA d b k t r) ^ (d - 3) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp]
    calc (-1 : ℤ) ^ (d - 2) * (((r : ℤ) * (t : ℤ) * (bpzA d b k t r) ^ (d - 3)) *
          (((r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (d - 3)) *
            ((-1 : ℤ) ^ (d - 2) * (bpzPdivA d b k t r) ^ (d - 2))))
        = ((-1 : ℤ) ^ (d - 2) * (-1 : ℤ) ^ (d - 2)) *
            ((r : ℤ) * (bpzPdivA d b k t r) ^ (d - 2) *
              ((r : ℤ) * (t : ℤ) ^ 2 * (b : ℤ) ^ (d - 2) *
                ((bpzA d b k t r) ^ (d - 3) * (bpzA d b k t r) ^ (d - 3)))) := by ring
      _ = _ := by rw [hsq, one_mul]
  have hterm2 : Equiv.Perm.sign cycD • ∏ j : Fin d, bpzXMat d b k t r (cycD j) j =
      (r : ℤ) * (bpzPdivA d b k t r) ^ (d - 2) * ((k : ℤ) * (bpzA d b k t r) ^ (2 * d - 4)) := by
    rw [sign_finShift d (by omega), Units.smul_def, zsmul_eq_mul,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ last),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h12, Finset.mem_univ i1⟩)]
    have hlast_e : bpzXMat d b k t r (cycD last) last = (r : ℤ) * (bpzA d b k t r) ^ (d - 2) := by
      have hc : (cycD last).1 = 0 := finShift_apply_last (by omega) rfl
      simp [bpzXMat, hc, last, show ¬ (0 : ℕ) = d - 1 by omega, show ¬ d - 1 = d - 2 by omega]
    have hi1_e : bpzXMat d b k t r (cycD i1) i1 = -((k : ℤ) * (bpzA d b k t r) ^ (d - 2)) := by
      have hc : (cycD i1).1 = d - 1 := by
        rw [finShift_apply_lt (by omega) (by dsimp [i1]; omega)]; dsimp [i1]; omega
      simp [bpzXMat, hc, i1]
    have hrest : (∏ j ∈ (Finset.univ.erase last).erase i1, bpzXMat d b k t r (cycD j) j) =
        (-(bpzPdivA d b k t r)) ^ (d - 2) := by
      have ht : ∀ j ∈ (Finset.univ.erase last).erase i1,
          bpzXMat d b k t r (cycD j) j = -(bpzPdivA d b k t r) := fun j hj => by
        have hne1 : j ≠ i1 := Finset.ne_of_mem_erase hj
        have hnel : j ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hjlt : j.1 < d - 2 := by
          have h1 : j.1 ≠ d - 2 := fun h => hne1 (Fin.ext h)
          have h2 : j.1 ≠ d - 1 := fun h => hnel (Fin.ext h)
          omega
        have hc : (cycD j).1 = j.1 + 1 := finShift_apply_lt (by omega) (by omega)
        simp only [bpzXMat, Matrix.of_apply]
        rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
      rw [Finset.prod_congr rfl ht, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
      congr 1
    rw [hlast_e, hi1_e, hrest]
    have hsignZ : ((((-1 : ℤˣ) ^ (d - 1) : ℤˣ) : ℤ)) = (-1 : ℤ) ^ (d - 1) := by push_cast; rfl
    rw [hsignZ, neg_eq_neg_one_mul (bpzPdivA d b k t r), mul_pow]
    have hpow1 : (-1 : ℤ) ^ (d - 1) = (-1 : ℤ) ^ (d - 2) * (-1 : ℤ) := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    have hsq : (-1 : ℤ) ^ (d - 2) * (-1 : ℤ) ^ (d - 2) = 1 := by rw [← mul_pow]; norm_num
    have hexp : (bpzA d b k t r) ^ (2 * d - 4) =
        (bpzA d b k t r) ^ (d - 2) * (bpzA d b k t r) ^ (d - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow1, hexp]
    calc ((-1 : ℤ) ^ (d - 2) * -1) * (((r : ℤ) * (bpzA d b k t r) ^ (d - 2)) *
          ((-((k : ℤ) * (bpzA d b k t r) ^ (d - 2))) *
            ((-1 : ℤ) ^ (d - 2) * (bpzPdivA d b k t r) ^ (d - 2))))
        = ((-1 : ℤ) ^ (d - 2) * (-1 : ℤ) ^ (d - 2)) *
            ((r : ℤ) * (bpzPdivA d b k t r) ^ (d - 2) *
              ((k : ℤ) * ((bpzA d b k t r) ^ (d - 2) * (bpzA d b k t r) ^ (d - 2)))) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [hterm1, hterm2]
  ring

/-- Exact formula for all `2^d` principal minors of `bpzXMat d b k t r`. -/
theorem bpzXMat_principal_minors (hd : 3 ≤ d) (S : Finset (Fin d)) :
    ((bpzXMat d b k t r).submatrix (Subtype.val : S → Fin d) Subtype.val).det =
      if S = ∅ then 1
      else if S = {⟨d - 1, by omega⟩} then (r : ℤ) * (t : ℤ) * (bpzA d b k t r) ^ (d - 3)
      else if S = Finset.univ.erase ⟨d - 1, by omega⟩ then
        (r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) *
          (bpzPdivA d b k t r) ^ (d - 2) * (bpzA d b k t r) ^ (d - 3)
      else if S = Finset.univ then
        (r : ℤ) * (bpzPdivA d b k t r) ^ (d - 2) *
          ((r : ℤ) * (t : ℤ) ^ 2 * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (2 * d - 6) +
            (k : ℤ) * (bpzA d b k t r) ^ (2 * d - 4))
      else 0 := by
  classical
  let last : Fin d := ⟨d - 1, by omega⟩
  by_cases h0 : S = ∅
  · subst h0
    rw [ite_eq_left rfl]
    exact Matrix.det_isEmpty
  · rw [ite_eq_right h0]
    by_cases h1 : S = {last}
    · subst h1
      rw [ite_eq_left rfl]
      rw [Matrix.det_unique]
      change bpzXMat d b k t r last last = _
      simp [bpzXMat, last, show ¬ d - 1 = d - 2 by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : S = Finset.univ.erase last
      · subst h2
        rw [ite_eq_left rfl]
        exact det_xmat_erase_last hd
      · rw [ite_eq_right h2]
        by_cases h3 : S = Finset.univ
        · subst h3
          rw [ite_eq_left rfl]
          exact det_xmat_univ hd
        · rw [ite_eq_right h3, Matrix.det_apply]
          simp only [Matrix.submatrix_apply]
          refine Finset.sum_eq_zero fun σ _ => ?_
          suffices hp : (∏ j : S, bpzXMat d b k t r (σ j).1 j.1) = 0 by rw [hp, smul_zero]
          by_contra hp
          have hnz : ∀ j : S, bpzXMat d b k t r (σ j).1 j.1 ≠ 0 := fun j hj =>
            hp (Finset.prod_eq_zero (Finset.mem_univ j) hj)
          have hex : ∃ j : Fin d, j ∈ S ∧ j.1 < d - 1 := by
            by_contra hall
            push Not at hall
            have hsub : S ⊆ {last} := fun j hj => by
              rw [Finset.mem_singleton]
              have := hall j hj
              exact Fin.ext (by dsimp [last]; omega)
            rcases Finset.subset_singleton_iff.1 hsub with hemp | heq
            · exact h0 hemp
            · exact h1 heq
          obtain ⟨hinit, _⟩ := xmat_perm_contains_init hd hnz hex
          by_cases hlastS : last ∈ S
          · apply h3
            ext j
            simp only [Finset.mem_univ, iff_true]
            by_cases hj : j.1 < d - 1
            · exact hinit j.1 hj
            · have : j = last := Fin.ext (by dsimp [last]; omega)
              rwa [this]
          · apply h2
            ext j
            rw [Finset.mem_erase]
            constructor
            · intro hj
              exact ⟨fun h => hlastS (h ▸ hj), Finset.mem_univ j⟩
            · rintro ⟨hne, _⟩
              have hjlt : j.1 < d - 1 := by
                have : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
                omega
              exact hinit j.1 hjlt

/-- Nonnegativity of `bpzXMat` cast to `ℝ`: `X'` is a `P_0`-matrix. -/
theorem bpzXMat_isP0 (hd : 3 ≤ d) :
    IsP0Matrix ((bpzXMat d b k t r).map (Int.cast : ℤ → ℝ)) := by
  intro S
  have hsub : ((bpzXMat d b k t r).map (Int.cast : ℤ → ℝ)).submatrix
      (Subtype.val : S → Fin d) (Subtype.val : S → Fin d) =
      ((bpzXMat d b k t r).submatrix (Subtype.val : S → Fin d) (Subtype.val : S → Fin d)).map
        (Int.cast : ℤ → ℝ) := rfl
  rw [hsub]
  change 0 ≤ ((RingHom.mapMatrix (Int.castRingHom ℝ))
      ((bpzXMat d b k t r).submatrix (Subtype.val : S → Fin d) Subtype.val)).det
  rw [← RingHom.map_det]
  change 0 ≤ (((bpzXMat d b k t r).submatrix (Subtype.val : S → Fin d) Subtype.val).det : ℝ)
  exact_mod_cast (by
    rw [bpzXMat_principal_minors hd S]
    have ha0 : 0 ≤ bpzA d b k t r := by unfold bpzA; positivity
    have hD0 : 0 ≤ bpzD d b k t := by unfold bpzD; positivity
    have hpdiv0 : 0 ≤ bpzPdivA d b k t r := by unfold bpzPdivA; positivity
    split_ifs <;> positivity : (0 : ℤ) ≤ _)

end XMinors

end BPZProof

end GoodBox
