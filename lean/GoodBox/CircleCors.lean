import GoodBox.FinitePower

/-!
# Section 3: Corollaries 3.6–3.8 (`cor_strict_attained_of`, `cor_dichotomy_of`, `cor_closed_nonattain_of`)

Deduces Corollaries 3.6, 3.7, and 3.8 from Theorem 3.5 (`stmt_thm_finite_power`) and Theorem 2.4
(`stmt_thm_zhu_main`):
* `GoodBox.cor_strict_attained_of`: strict right-monotonicity of `Θ(E_x^o)` at every attained
  point, plus `k < Θ(E_{p/q})` for `k < p / q` (`k ≥ 2`) and `√5 < Θ(E_{p/q})` for `5/2 < p / q`;
* `GoodBox.cor_dichotomy_of`: non-attainment on `[x, x + δ)` whenever `Θ(E_·^o)` is constant on
  `[x, x + δ]`;
* `GoodBox.cor_closed_nonattain_of`: non-attainment of `Θ(E_x^c)` at every finite power for
  `x > 2`, and sharpness `α(E_2^c) = 1 = Θ(E_2^c)`.
-/

namespace GoodBox

namespace CircleProof

/-- For every integer `k ≥ 2`, `k ≤ indepNum (strongPow (openCircleGraph k) 1)`. -/
private theorem int_le_indepNum_openCircle {k : ℕ} (hk : 2 ≤ k) :
    k ≤ indepNum (strongPow (openCircleGraph (k : ℝ)) 1) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let f : Fin k → (Fin 1 → Circle) := fun j _ => (((j.1 : ℝ) / (k : ℝ) : ℝ) : Circle)
  have hdist : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      1 / (k : ℝ) ≤ dist (f j₁ ⟨0, Nat.zero_lt_one⟩) (f j₂ ⟨0, Nat.zero_lt_one⟩) := by
    intro j₁ j₂ hne
    have h10 : 0 ≤ (j₁.1 : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) hk_pos.le
    have h11 : (j₁.1 : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).2 (by exact_mod_cast j₁.2)
    have h20 : 0 ≤ (j₂.1 : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) hk_pos.le
    have h21 : (j₂.1 : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).2 (by exact_mod_cast j₂.2)
    change 1 / (k : ℝ) ≤ dist (((j₁.1 : ℝ) / (k : ℝ) : ℝ) : Circle)
      (((j₂.1 : ℝ) / (k : ℝ) : ℝ) : Circle)
    rw [dist_coe_eq_min h10 h11 h20 h21]
    have hval_ne : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    have habs_lo : 1 / (k : ℝ) ≤ |(j₁.1 : ℝ) / (k : ℝ) - (j₂.1 : ℝ) / (k : ℝ)| := by
      rw [← sub_div, abs_div, abs_of_pos hk_pos]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have habs_hi : |(j₁.1 : ℝ) / (k : ℝ) - (j₂.1 : ℝ) / (k : ℝ)| ≤ ((k : ℝ) - 1) / (k : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hk_pos]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have h1 : (j₁.1 : ℝ) ≤ (k : ℝ) - 1 := by
        have : j₁.1 + 1 ≤ k := j₁.2
        have : (j₁.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (j₂.1 : ℝ) ≤ (k : ℝ) - 1 := by
        have : j₂.1 + 1 ≤ k := j₂.2
        have : (j₂.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_le]; constructor <;> linarith
    refine le_min habs_lo ?_
    have heq : 1 - ((k : ℝ) - 1) / (k : ℝ) = 1 / (k : ℝ) := by field_simp; ring
    linarith
  have hf_inj : Function.Injective f := fun j₁ j₂ h => by
    by_contra hne
    have h1 := hdist j₁ j₂ hne
    rw [h, dist_self] at h1
    exact not_lt_of_ge h1 (one_div_pos.2 hk_pos)
  let S : Finset (Fin 1 → Circle) := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hSind : (strongPow (openCircleGraph (k : ℝ)) 1).IsIndepSet (S : Set _) := by
    rintro _ hx _ hy hxy hadj
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.1 hy
    have hne : j₁ ≠ j₂ := fun h => hxy (congrArg f h)
    have h1 := hdist j₁ j₂ hne
    rcases hadj.2 ⟨0, Nat.zero_lt_one⟩ with heq | hlt
    · rw [heq, dist_self] at h1; exact not_lt_of_ge h1 (one_div_pos.2 hk_pos)
    · exact not_lt_of_ge h1 hlt.2
  exact le_csSup (indepNum_bddAbove_of_bound (indepSet_card_openCircle_le hk_pos (m := 1)))
    ⟨S, hScard, hSind⟩

/-- `5 ≤ indepNum (strongPow (openCircleGraph (5 / 2)) 2)` via `{(j/5, (2j mod 5)/5) : j < 5}`. -/
private theorem five_le_indepNum_openCircle_five_halves :
    5 ≤ indepNum (strongPow (openCircleGraph ((5 : ℝ) / 2)) 2) := by
  classical
  let f : Fin 5 → (Fin 2 → Circle) := fun j i =>
    if i.1 = 0 then (((j.1 : ℝ) / 5 : ℝ) : Circle)
    else ((((2 * j.1 % 5 : ℕ) : ℝ) / 5 : ℝ) : Circle)
  have hdist_mod : ∀ a b : ℕ, a < 5 → b < 5 →
      dist (((a : ℝ) / 5 : ℝ) : Circle) (((b : ℝ) / 5 : ℝ) : Circle) =
        min (|(a : ℝ) - (b : ℝ)| / 5) (1 - |(a : ℝ) - (b : ℝ)| / 5) := by
    intro a b ha hb
    rw [dist_coe_eq_min (by positivity) (by rw [div_lt_one (by norm_num)]; exact_mod_cast ha)
      (by positivity) (by rw [div_lt_one (by norm_num)]; exact_mod_cast hb),
      ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hsep : ∀ j₁ j₂ : Fin 5, j₁ ≠ j₂ →
      ∃ i : Fin 2, 2 / 5 ≤ dist (f j₁ i) (f j₂ i) := by
    intro j₁ j₂ hne
    have hval : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    have h1 := j₁.2
    have h2 := j₂.2
    by_cases hc0 : (j₁.1 + 5 - j₂.1) % 5 = 2 ∨ (j₁.1 + 5 - j₂.1) % 5 = 3
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [f]
      rw [ite_eq_left rfl, ite_eq_left rfl, hdist_mod j₁.1 j₂.1 h1 h2]
      have habs : |(j₁.1 : ℝ) - (j₂.1 : ℝ)| = 2 ∨ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| = 3 := by
        rcases hc0 with h | h
        · by_cases hlt : j₂.1 ≤ j₁.1
          · left; have : j₁.1 = j₂.1 + 2 := by omega
            rw [this]; push_cast; rw [show (j₂.1 : ℝ) + 2 - j₂.1 = 2 by ring, abs_of_pos (by norm_num)]
          · right; have : j₂.1 = j₁.1 + 3 := by omega
            rw [this]; push_cast; rw [show (j₁.1 : ℝ) - (j₁.1 + 3) = -3 by ring, abs_neg,
              abs_of_pos (by norm_num)]
        · by_cases hlt : j₂.1 ≤ j₁.1
          · right; have : j₁.1 = j₂.1 + 3 := by omega
            rw [this]; push_cast; rw [show (j₂.1 : ℝ) + 3 - j₂.1 = 3 by ring, abs_of_pos (by norm_num)]
          · left; have : j₂.1 = j₁.1 + 2 := by omega
            rw [this]; push_cast; rw [show (j₁.1 : ℝ) - (j₁.1 + 2) = -2 by ring, abs_neg,
              abs_of_pos (by norm_num)]
      rcases habs with h | h <;> rw [h] <;> norm_num
    · refine ⟨⟨1, by omega⟩, ?_⟩
      dsimp only [f]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num),
        hdist_mod (2 * j₁.1 % 5) (2 * j₂.1 % 5) (Nat.mod_lt _ (by norm_num))
          (Nat.mod_lt _ (by norm_num))]
      set a := 2 * j₁.1 % 5
      set b := 2 * j₂.1 % 5
      have hfin5 : ∀ x y : Fin 5, x ≠ y →
          ¬ ((x.1 + 5 - y.1) % 5 = 2 ∨ (x.1 + 5 - y.1) % 5 = 3) →
          (2 * x.1 % 5 = 2 * y.1 % 5 + 2 ∨ 2 * y.1 % 5 = 2 * x.1 % 5 + 3) ∨
          (2 * x.1 % 5 = 2 * y.1 % 5 + 3 ∨ 2 * y.1 % 5 = 2 * x.1 % 5 + 2) := by decide
      have hab : (a = b + 2 ∨ b = a + 3) ∨ (a = b + 3 ∨ b = a + 2) := hfin5 j₁ j₂ hne hc0
      have habs : |(a : ℝ) - (b : ℝ)| = 2 ∨ |(a : ℝ) - (b : ℝ)| = 3 := by
        rcases hab with (h | h) | (h | h)
        · left; rw [h]; push_cast; rw [show (b : ℝ) + 2 - b = 2 by ring, abs_of_pos (by norm_num)]
        · right; rw [h]; push_cast; rw [show (a : ℝ) - (a + 3) = -3 by ring, abs_neg,
            abs_of_pos (by norm_num)]
        · right; rw [h]; push_cast; rw [show (b : ℝ) + 3 - b = 3 by ring, abs_of_pos (by norm_num)]
        · left; rw [h]; push_cast; rw [show (a : ℝ) - (a + 2) = -2 by ring, abs_neg,
            abs_of_pos (by norm_num)]
      rcases habs with h | h <;> rw [h] <;> norm_num
  have hf_inj : Function.Injective f := fun j₁ j₂ h => by
    by_contra hne
    obtain ⟨i, hi⟩ := hsep j₁ j₂ hne
    rw [h, dist_self] at hi
    norm_num at hi
  let S : Finset (Fin 2 → Circle) := Finset.univ.image f
  have hScard : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hSind : (strongPow (openCircleGraph ((5 : ℝ) / 2)) 2).IsIndepSet (S : Set _) := by
    rintro _ hx _ hy hxy hadj
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.1 hy
    have hne : j₁ ≠ j₂ := fun h => hxy (congrArg f h)
    obtain ⟨i, hi⟩ := hsep j₁ j₂ hne
    rcases hadj.2 i with heq | hlt
    · rw [heq, dist_self] at hi; norm_num at hi
    · have h1 : 1 / ((5 : ℝ) / 2) = 2 / 5 := by norm_num
      linarith [hlt.2]
  exact le_csSup (indepNum_bddAbove_of_bound (indepSet_card_openCircle_le (by norm_num) (m := 2)))
    ⟨S, hScard, hSind⟩

end CircleProof

open CircleProof

/-- **Corollary 3.6** (`cor:strict-attained`): strict right-monotonicity of `Θ(E_x^o)` at every
point where `Θ` is attained at a finite power, plus strict fraction-graph bounds above integers
`k ≥ 2` and `5 / 2`. -/
theorem cor_strict_attained_of (hFin : stmt_thm_finite_power) (hZhu : stmt_thm_zhu_main) :
    stmt_cor_strict_attained := by
  refine ⟨?_, ?_, ?_⟩
  · -- General attained point `x ≥ 2`, `x < x'`.
    rintro x x' hx hxx' ⟨m, hm, hatt⟩
    set eps : ℝ := 1 / x - 1 / x'
    let n : ℕ := max 1 (Nat.ceil (1 / (2 * eps)))
    have hn1 : 1 ≤ n := le_max_left 1 _
    have hn_ge : 1 / (2 * eps) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    let D : ℕ := redD n
    have hD1 : 1 ≤ D := redD_pos n
    have hGood : IsGoodBox (fun _ : Fin D => n) := (hZhu.1 n hn1).1
    obtain ⟨-, hpart1, -⟩ := hFin x x' m hx hxx' hm
    obtain ⟨-, ⟨hlt, hle⟩, -⟩ := hpart1 D n hD1 hn1 hn_ge hGood
    rw [hatt]
    exact lt_of_lt_of_le hlt hle
  · -- Integer `k ≥ 2`, `k < p / q`.
    intro k p q hk hp hq hlt
    have hk_le : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    set eps : ℝ := 1 / (k : ℝ) - 1 / ((p : ℝ) / (q : ℝ))
    let n : ℕ := max 1 (Nat.ceil (1 / (2 * eps)))
    have hn1 : 1 ≤ n := le_max_left 1 _
    have hn_ge : 1 / (2 * eps) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    let D : ℕ := redD n
    have hD1 : 1 ≤ D := redD_pos n
    have hGood : IsGoodBox (fun _ : Fin D => n) := (hZhu.1 n hn1).1
    obtain ⟨-, hpart1, -⟩ := hFin (k : ℝ) ((p : ℝ) / (q : ℝ)) 1 hk_le hlt le_rfl
    obtain ⟨-, ⟨hlt_root, -⟩, hrat⟩ := hpart1 D n hD1 hn1 hn_ge hGood
    obtain ⟨-, hle_cap⟩ := hrat p q hp hq rfl
    have hkM : (k : ℝ) ≤ ((indepNum (strongPow (openCircleGraph (k : ℝ)) 1) : ℝ)) ^
        ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by
      rw [Nat.cast_one, div_one, Real.rpow_one]
      exact_mod_cast int_le_indepNum_openCircle hk
    exact lt_of_le_of_lt hkM (lt_of_lt_of_le hlt_root hle_cap)
  · -- `5 / 2 < p / q`.
    intro p q hp hq hlt
    set eps : ℝ := 1 / ((5 : ℝ) / 2) - 1 / ((p : ℝ) / (q : ℝ))
    let n : ℕ := max 1 (Nat.ceil (1 / (2 * eps)))
    have hn1 : 1 ≤ n := le_max_left 1 _
    have hn_ge : 1 / (2 * eps) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    let D : ℕ := redD n
    have hD1 : 1 ≤ D := redD_pos n
    have hGood : IsGoodBox (fun _ : Fin D => n) := (hZhu.1 n hn1).1
    obtain ⟨-, hpart1, -⟩ := hFin ((5 : ℝ) / 2) ((p : ℝ) / (q : ℝ)) 2 (by norm_num) hlt (by norm_num)
    obtain ⟨-, ⟨hlt_root, -⟩, hrat⟩ := hpart1 D n hD1 hn1 hn_ge hGood
    obtain ⟨-, hle_cap⟩ := hrat p q hp hq rfl
    have h5M : Real.sqrt 5 ≤ ((indepNum (strongPow (openCircleGraph ((5 : ℝ) / 2)) 2) : ℝ)) ^
        ((1 : ℝ) / ((2 : ℕ) : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Nat.cast_ofNat]
      exact Real.rpow_le_rpow (by norm_num)
        (by exact_mod_cast five_le_indepNum_openCircle_five_halves) (by norm_num)
    exact lt_of_le_of_lt h5M (lt_of_lt_of_le hlt_root hle_cap)

/-- **Corollary 3.7** (`cor:dichotomy`): on any non-degenerate interval `[x, x + δ]` where
`Θ(E_·^o)` is constant, no point in `[x, x + δ)` attains `Θ` at any finite power. -/
theorem cor_dichotomy_of (hStr : stmt_cor_strict_attained) : stmt_cor_dichotomy := by
  intro x δ hx hδ hconst y hxy hy_lt m hatt
  have hlt := hStr.1 y (x + δ) (hx.trans hxy) hy_lt ⟨m, hatt⟩
  rw [hconst y hxy hy_lt.le, hconst (x + δ) (by linarith) le_rfl] at hlt
  exact lt_irrefl _ hlt

/-- **Corollary 3.8** (`cor:closed-nonattain`): for every `x > 2`, `Θ(E_x^c)` is never attained
at any finite power, and this threshold is sharp (`α(E_2^c) = 1 = Θ(E_2^c)`). -/
theorem cor_closed_nonattain_of (hFin : stmt_thm_finite_power) (hZhu : stmt_thm_zhu_main) :
    stmt_cor_closed_nonattain := by
  classical
  constructor
  · intro x m hx hm
    have hx_pos : 0 < x := by linarith
    set M : ℕ := indepNum (strongPow (closedCircleGraph x) m)
    have hM_ge2 : 2 ≤ M := by
      have h1 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      exact h1.trans (two_pow_le_indepNum_closedCircle hx m)
    obtain ⟨S, hScard, hSind⟩ :=
      exists_indepSet_of_indepNum (indepSet_card_closedCircle_le hx_pos (m := m))
    let dInf : (Fin m → Circle) → (Fin m → Circle) → ℝ := fun u v =>
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r => dist (u r) (v r))
    let P : Finset ((Fin m → Circle) × (Fin m → Circle)) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hP_ne : P.Nonempty := by
      have h1 : 1 < S.card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h1
      exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv⟩⟩
    let δ : ℝ := P.inf' hP_ne fun p => dInf p.1 p.2
    have hδ_gt : 1 / x < δ := by
      refine (Finset.lt_inf'_iff hP_ne).2 fun ⟨u, v⟩ hp => ?_
      obtain ⟨hp', huv⟩ := Finset.mem_filter.1 hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.1 hp'
      have hnot : ¬ (strongPow (closedCircleGraph x) m).Adj u v := hSind hu hv huv
      have hex : ∃ r : Fin m, ¬ (u r = v r ∨ (closedCircleGraph x).Adj (u r) (v r)) := by
        by_contra hall; push Not at hall; exact hnot ⟨huv, hall⟩
      obtain ⟨r, hr⟩ := hex
      push Not at hr
      have hlt : 1 / x < dist (u r) (v r) := by
        by_contra hle; push Not at hle; exact hr.2 ⟨hr.1, hle⟩
      exact lt_of_lt_of_le hlt (Finset.le_sup' (fun r => dist (u r) (v r)) (Finset.mem_univ r))
    have hδ_le : δ ≤ 1 / 2 := by
      have ⟨p, hp⟩ := hP_ne
      exact (Finset.inf'_le_iff hP_ne).2 ⟨p, hp, Finset.sup'_le _ _ fun r _ => dist_le_half _ _⟩
    have hδ_pos : 0 < δ := lt_trans (one_div_pos.2 hx_pos) hδ_gt
    set y : ℝ := 1 / δ
    have hy_ge2 : 2 ≤ y := by
      dsimp only [y]; rw [le_div_iff₀ hδ_pos]; linarith
    have hy_lt : y < x := by
      dsimp only [y]; rw [div_lt_iff₀ hδ_pos]
      rwa [div_lt_iff₀ hx_pos, mul_comm] at hδ_gt
    have hMy : indepNum (strongPow (openCircleGraph y) m) = M := by
      refine le_antisymm ?_ ?_
      · refine indepNum_le_of_bound fun T hT => ?_
        have hT_closed : (strongPow (closedCircleGraph x) m).IsIndepSet (T : Set _) := by
          intro u hu v hv huv hadj
          refine hT hu hv huv ⟨huv, fun r => ?_⟩
          rcases hadj.2 r with heq | hle
          · exact Or.inl heq
          · refine Or.inr ⟨hle.1, lt_of_le_of_lt hle.2 ?_⟩
            exact one_div_lt_one_div_of_lt (by linarith) hy_lt
        exact le_csSup (indepNum_bddAbove_of_bound (indepSet_card_closedCircle_le hx_pos (m := m)))
          ⟨T, rfl, hT_closed⟩
      · have hS_open : (strongPow (openCircleGraph y) m).IsIndepSet (S : Set _) := by
          intro u hu v hv huv hadj
          have hp : (u, v) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv⟩
          have hle_dInf : δ ≤ dInf u v :=
            (Finset.inf'_le_iff hP_ne).2 ⟨(u, v), hp, le_rfl⟩
          obtain ⟨r, -, hr_eq⟩ := Finset.exists_mem_eq_sup'
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r => dist (u r) (v r))
          have hr_ge : 1 / y ≤ dist (u r) (v r) := by
            have hy_inv : 1 / y = δ := one_div_one_div δ
            rw [hy_inv, ← hr_eq]; exact hle_dInf
          rcases hadj.2 r with heq | hlt
          · rw [heq, dist_self] at hr_ge; exact not_lt_of_ge hr_ge (one_div_pos.2 (by linarith))
          · exact not_lt_of_ge hr_ge hlt.2
        exact le_csSup (indepNum_bddAbove_of_bound
          (indepSet_card_openCircle_le (by linarith : 0 < y) (m := m))) ⟨S, hScard, hS_open⟩
    set eps : ℝ := 1 / y - 1 / x
    let nc : ℕ := Nat.floor (1 / (2 * eps)) + 1
    have hnc1 : 1 ≤ nc := Nat.succ_pos _
    have hnc_gt : 1 / (2 * eps) < (nc : ℝ) := by
      dsimp only [nc]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    let D : ℕ := redD nc
    have hD1 : 1 ≤ D := redD_pos nc
    have hGood : IsGoodBox (fun _ : Fin D => nc) := (hZhu.1 nc hnc1).1
    obtain ⟨-, -, hpart2⟩ := hFin y x m hy_ge2 hy_lt hm
    obtain ⟨hMD, hlt_root, hle_cap⟩ := hpart2 D nc hD1 hnc1 hnc_gt hGood
    rw [hMy] at hMD hlt_root hle_cap
    have hstrict : (M : ℝ) ^ ((1 : ℝ) / (m : ℝ)) < shannonCap (closedCircleGraph x) :=
      lt_of_lt_of_le hlt_root hle_cap
    exact ⟨D, hD1, hMD, hstrict, fun hatt => ne_of_lt hstrict hatt.2.symm⟩
  · -- Sharpness at `x = 2`: `closedCircleGraph 2` is complete.
    have hall_adj : ∀ u v : Circle, u ≠ v → (closedCircleGraph 2).Adj u v := fun u v huv =>
      ⟨huv, dist_le_half u v⟩
    have h1_base : indepNum (closedCircleGraph 2) = 1 := by
      refine le_antisymm (indepNum_le_of_bound fun S hS => Finset.card_le_one.2 fun u hu v hv => ?_) ?_
      · by_contra huv; exact hS hu hv huv (hall_adj u v huv)
      · exact le_csSup (indepNum_bddAbove_of_bound (B := 1) fun S hS =>
          Finset.card_le_one.2 fun u hu v hv => by
            by_contra huv; exact hS hu hv huv (hall_adj u v huv))
          ⟨{0}, rfl, fun a ha b hb hne => by
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
            exact absurd (ha.trans hb.symm) hne⟩
    have h1_pow : ∀ d : ℕ, 1 ≤ d → indepNum (strongPow (closedCircleGraph 2) d) = 1 := by
      intro d _
      have hall_d : ∀ u v : Fin d → Circle, u ≠ v → (strongPow (closedCircleGraph 2) d).Adj u v :=
        fun u v huv => ⟨huv, fun r => by
          by_cases h : u r = v r
          · exact Or.inl h
          · exact Or.inr (hall_adj _ _ h)⟩
      refine le_antisymm (indepNum_le_of_bound fun S hS => Finset.card_le_one.2 fun u hu v hv => ?_) ?_
      · by_contra huv; exact hS hu hv huv (hall_d u v huv)
      · exact le_csSup (indepNum_bddAbove_of_bound (B := 1) fun S hS =>
          Finset.card_le_one.2 fun u hu v hv => by
            by_contra huv; exact hS hu hv huv (hall_d u v huv))
          ⟨{0}, rfl, fun a ha b hb hne => by
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
            exact absurd (ha.trans hb.symm) hne⟩
    refine ⟨h1_base, ?_⟩
    unfold shannonCap
    have hset : {r : ℝ | ∃ d : ℕ, 1 ≤ d ∧
        r = ((indepNum (strongPow (closedCircleGraph 2) d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))} = {1} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨d, hd, rfl⟩
        rw [h1_pow d hd, Nat.cast_one, Real.one_rpow]
      · rintro rfl
        exact ⟨1, le_rfl, by rw [h1_pow 1 le_rfl, Nat.cast_one, Real.one_rpow]⟩
    rw [hset, csSup_singleton]

end GoodBox
