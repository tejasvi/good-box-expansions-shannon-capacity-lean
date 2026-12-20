import GoodBox.CircleCover

/-!
# Section 3: Proof of Theorem 3.5 (`GoodBox.thm_finite_power_of`)

Combines Lemma 3.2 (`stmt_lem_bracelet_lift`) and Lemma 3.4 (`stmt_lem_torus_emb`) with the
arc clique-cover and fraction-graph cohomomorphism bounds of `CircleCover.lean` to prove
**Theorem 3.5** (`GoodBox.thm_finite_power_of : stmt_lem_bracelet_lift → stmt_lem_torus_emb →
stmt_thm_finite_power`).
-/

namespace GoodBox

namespace CircleProof

/-- Combining a good box `B(n^D)` (via `stmt_lem_bracelet_lift`) with a bracelet cohomomorphism
`ψ : B_{M, n} →g (G^{\boxtimes m})ᶜ` yields an independent set of size `M^D + 1` in
`G^{\boxtimes (m * D)}`. -/
theorem indep_of_bracelet_hom (hLift : stmt_lem_bracelet_lift)
    {V : Type*} {G : SimpleGraph V} {m D M n B : ℕ}
    (hm : 1 ≤ m) (hM : 2 ≤ M) (hn : 1 ≤ n)
    (hGood : IsGoodBox (fun _ : Fin D => n))
    (ψ : (braceletGraph M n) →g (strongPow G m)ᶜ)
    (hB : ∀ S : Finset (Fin (m * D) → V),
      (strongPow G (m * D)).IsIndepSet (S : Set _) → S.card ≤ B) :
    M ^ D + 1 ≤ indepNum (strongPow G (m * D)) := by
  classical
  obtain ⟨⟨_, col, φ, -, -, hcol_adj⟩, -⟩ := hLift D M (fun _ : Fin D => n) hM (fun _ => hn) hGood
  let e : Fin (m * D) ≃ Fin D × Fin m :=
    { toFun := fun k => (⟨k.1 / m, (Nat.div_lt_iff_lt_mul (by omega)).2 (lt_of_lt_of_eq k.2 (mul_comm m D))⟩,
        ⟨k.1 % m, Nat.mod_lt k.1 (by omega)⟩)
      invFun := fun p => ⟨p.1.1 * m + p.2.1, by
        have h1 : p.1.1 * m + p.2.1 < p.1.1 * m + m := Nat.add_lt_add_left p.2.2 _
        have h2 : p.1.1 * m + m = (p.1.1 + 1) * m := by ring
        have h3 : (p.1.1 + 1) * m ≤ D * m := Nat.mul_le_mul_right m p.1.2
        rw [mul_comm m D]; omega⟩
      left_inv := fun k => Fin.ext (by
        change k.1 / m * m + k.1 % m = k.1
        rw [mul_comm]; exact Nat.div_add_mod k.1 m)
      right_inv := fun ⟨i, r⟩ => Prod.ext
        (Fin.ext (by
          change (i.1 * m + r.1) / m = i.1
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.2, add_zero]))
        (Fin.ext (by
          change (i.1 * m + r.1) % m = r.1
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])) }
  let F : Fin (M ^ D + 1) → (Fin (m * D) → V) := fun u k => ψ (φ (e k).1 u) (e k).2
  have hsep : ∀ u v : Fin (M ^ D + 1), u ≠ v →
      ∃ k : Fin (m * D), F u k ≠ F v k ∧ ¬ G.Adj (F u k) (F v k) := by
    intro u v huv
    set i : Fin D := col u v
    have hbadj : (braceletGraph M n).Adj (φ i u) (φ i v) := hcol_adj i u v huv rfl
    have hcadj : ((strongPow G m)ᶜ).Adj (ψ (φ i u)) (ψ (φ i v)) := ψ.map_rel hbadj
    have hne : ψ (φ i u) ≠ ψ (φ i v) := hcadj.1
    have hnot : ¬ (strongPow G m).Adj (ψ (φ i u)) (ψ (φ i v)) := hcadj.2
    have hex : ∃ r : Fin m, ¬ (ψ (φ i u) r = ψ (φ i v) r ∨ G.Adj (ψ (φ i u) r) (ψ (φ i v) r)) := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hne, hall⟩
    obtain ⟨r, hr⟩ := hex
    push Not at hr
    refine ⟨e.symm (i, r), ?_⟩
    dsimp only [F]
    rw [e.apply_symm_apply]
    exact hr
  have hF_inj : Function.Injective F := by
    intro u v h
    by_contra huv
    obtain ⟨k, hk, -⟩ := hsep u v huv
    exact hk (congrFun h k)
  let S : Finset (Fin (m * D) → V) := Finset.univ.image F
  have hScard : S.card = M ^ D + 1 := by
    rw [Finset.card_image_of_injective _ hF_inj, Finset.card_univ, Fintype.card_fin]
  have hSind : (strongPow G (m * D)).IsIndepSet (S : Set _) := by
    rintro _ hx _ hy hxy hadj
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    have huv : u ≠ v := fun h => hxy (congrArg F h)
    obtain ⟨k, hkne, hknadj⟩ := hsep u v huv
    rcases hadj.2 k with heq | hlt
    · exact hkne heq
    · exact hknadj hlt
  exact le_csSup (indepNum_bddAbove_of_bound hB) ⟨S, hScard, hSind⟩

/-- Strict root inequality `M^{1/m} < (M^D + 1)^{1/(m*D)}` for `1 ≤ M, 1 ≤ m, 1 ≤ D`. -/
theorem rpow_lt_pow_add_one_rpow {M m D : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) (hD : 1 ≤ D) :
    (M : ℝ) ^ ((1 : ℝ) / (m : ℝ)) < ((M ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((m * D : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlt : ((M : ℝ) ^ D) < ((M ^ D + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlhs : (M : ℝ) ^ ((1 : ℝ) / (m : ℝ)) =
      ((M : ℝ) ^ D) ^ ((1 : ℝ) / ((m * D : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    rw [Nat.cast_mul]
    field_simp
  rw [hlhs]
  exact Real.rpow_lt_rpow (by positivity) hlt (by positivity)

end CircleProof

open CircleProof

/-- **Theorem 3.5** (`thm:finite-power`): finite-power strict monotonicity on open circle,
fraction, and closed circle graphs via good boxes. -/
theorem thm_finite_power_of (hLift : stmt_lem_bracelet_lift) (hTorus : stmt_lem_torus_emb) :
    stmt_thm_finite_power := by
  intro x x' m hx hxx' hm
  have hx_pos : 0 < x := by linarith
  have hx'_pos : 0 < x' := by linarith
  set M : ℕ := indepNum (strongPow (openCircleGraph x) m)
  set eps : ℝ := 1 / x - 1 / x'
  have heps_pos : 0 < eps := sub_pos.2 (one_div_lt_one_div_of_lt hx_pos hxx')
  have h2m_le : 2 ^ m ≤ M := two_pow_le_indepNum_openCircle hx m
  have hM_le : (M : ℝ) ≤ (Nat.ceil x : ℝ) ^ m := by
    exact_mod_cast indepNum_openCircle_le hx_pos m
  have hM_ge2 : 2 ≤ M := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  obtain ⟨S, hScard, hSind⟩ :=
    exists_indepSet_of_indepNum (indepSet_card_openCircle_le hx_pos (m := m))
  let eS : Fin M ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let v : Fin M → (Fin m → Circle) := fun i => (eS i).1
  have hv_inj : Function.Injective v := fun i j h => eS.injective (Subtype.ext h)
  have hv_range : Set.range v = (S : Set (Fin m → Circle)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (eS i).2
    · intro hy; exact ⟨eS.symm ⟨y, hy⟩, by dsimp only [v]; rw [eS.apply_symm_apply]⟩
  have hv_ind : (strongPow (openCircleGraph x) m).IsIndepSet (Set.range v) := by
    rwa [hv_range]
  obtain ⟨hTorus_open, hTorus_closed⟩ := hTorus.1 x x' m M hx hxx' hm hM_ge2 v hv_inj hv_ind
  set Δ₀ : ℝ := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun r => dist (v ⟨0, by omega⟩ r) (v ⟨1, by omega⟩ r))
  have hΔ₀_le : Δ₀ ≤ 1 / 2 := Finset.sup'_le _ _ fun r _ => dist_le_half _ _
  have hratio_le : Δ₀ / eps ≤ 1 / (2 * eps) := by
    rw [div_le_iff₀ heps_pos]
    have heq : 1 / (2 * eps) * eps = 1 / 2 := by field_simp
    rw [heq]
    exact hΔ₀_le
  refine ⟨⟨h2m_le, hM_le⟩, ?_, ?_⟩
  · -- Part (1): open circle graph and rational fraction graph.
    intro D n hD hn hn_ge hGood
    obtain ⟨ψ⟩ := hTorus_open n hn (hratio_le.trans hn_ge)
    have hMD : M ^ D + 1 ≤ indepNum (strongPow (openCircleGraph x') (m * D)) :=
      indep_of_bracelet_hom hLift hm hM_ge2 hn hGood ψ
        (indepSet_card_openCircle_le hx'_pos (m := m * D))
    have hmD : 1 ≤ m * D := Nat.mul_pos hm hD
    refine ⟨hMD, ⟨rpow_lt_pow_add_one_rpow (by omega) hm hD,
      le_shannonCap_openCircle hx'_pos hmD hMD⟩, ?_⟩
    intro p q hp hq hx'eq
    have hfrac : M ^ D + 1 ≤ indepNum (strongPow (fracGraph p q) (m * D)) :=
      (hx'eq ▸ hMD).trans (indepNum_openCircle_le_fracGraph hp hq)
    exact ⟨hfrac, le_shannonCap_fracGraph hp hmD hfrac⟩
  · -- Part (2): closed circle graph.
    intro D nc hD hnc hnc_gt hGood
    obtain ⟨ψ⟩ := hTorus_closed nc hnc (lt_of_le_of_lt hratio_le hnc_gt)
    have hMD : M ^ D + 1 ≤ indepNum (strongPow (closedCircleGraph x') (m * D)) :=
      indep_of_bracelet_hom hLift hm hM_ge2 hnc hGood ψ
        (indepSet_card_closedCircle_le hx'_pos (m := m * D))
    have hmD : 1 ≤ m * D := Nat.mul_pos hm hD
    exact ⟨hMD, rpow_lt_pow_add_one_rpow (by omega) hm hD,
      le_shannonCap_closedCircle hx'_pos hmD hMD⟩

end GoodBox
