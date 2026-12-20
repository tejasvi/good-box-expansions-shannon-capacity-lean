import GoodBox.Spec2

/-!
# Section 3: Circle distance, arc clique covers, and fraction-graph cohomomorphisms

Foundational lemmas for Theorem 3.5 and Corollaries 3.6–3.8:
* `exists_rep_Ico01`, `dist_coe_eq_min`, `dist_le_half`, `dist_zero_half`: elementary distance
  identities on `Circle = AddCircle (1 : ℝ)`;
* clique-cover upper bounds `indepNum (strongPow (openCircleGraph x) m) ≤ (Nat.ceil x) ^ m` and
  `2 ^ m ≤ indepNum ...`, together with `BddAbove` for `indepNum` and `shannonCap`;
* `indepNum_openCircle_le_fracGraph`: the cohomomorphism `ρ_p : Circle → ZMod p` (`t ↦ ⌊p t⌋`)
  transfers independent sets from `(openCircleGraph (p / q))^{\boxtimes d}` to
  `(fracGraph p q)^{\boxtimes d}`;
* `redD_pos`: `1 ≤ redD n` for all `n : ℕ`.
-/

namespace GoodBox

namespace CircleProof

/-! ### Elementary distance identities on `Circle = AddCircle (1 : ℝ)` -/

theorem coe_sub_int_eq (r : ℝ) (k : ℤ) :
    (((r - (k : ℝ) : ℝ) : Circle)) = ((r : ℝ) : Circle) := by
  have hzero : (((r - (r - (k : ℝ)) : ℝ) : Circle)) = 0 := by
    rw [sub_sub_cancel]
    exact (QuotientAddGroup.eq_zero_iff (k : ℝ)).2 ⟨k, by simp [zsmul_eq_mul]⟩
  exact (sub_eq_zero.1 (by rwa [← QuotientAddGroup.mk_sub])).symm

theorem exists_rep_Ico01 (u : Circle) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ((t : ℝ) : Circle) = u := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨Int.fract r, Int.fract_nonneg r, Int.fract_lt_one r, ?_⟩
  exact coe_sub_int_eq r ⌊r⌋

theorem norm_coe_eq_abs_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) :
    ‖((y : ℝ) : Circle)‖ = |y| := by
  have h1 : |y| ≤ |(1 : ℝ)| / 2 := by simpa only [abs_one] using hy
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := y) (by norm_num)).2 h1

theorem dist_coe_le_abs (a b : ℝ) : dist ((a : ℝ) : Circle) ((b : ℝ) : Circle) ≤ |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  by_cases h : |a - b| ≤ 1 / 2
  · exact (norm_coe_eq_abs_of_abs_le_half h).le
  · push Not at h
    rw [← coe_sub_int_eq (a - b) (round (a - b)),
      norm_coe_eq_abs_of_abs_le_half (abs_sub_round (a - b))]
    exact (abs_sub_round (a - b)).trans h.le

theorem dist_coe_eq_min {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    dist ((a : ℝ) : Circle) ((b : ℝ) : Circle) = min |a - b| (1 - |a - b|) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  set x : ℝ := a - b
  have hx_lo : -1 < x := by dsimp only [x]; linarith
  have hx_hi : x < 1 := by dsimp only [x]; linarith
  by_cases hhalf : |x| ≤ 1 / 2
  · rw [norm_coe_eq_abs_of_abs_le_half hhalf, min_eq_left (by linarith)]
  · push Not at hhalf
    rw [min_eq_right (by linarith)]
    rcases le_or_gt 0 x with hx0 | hx0
    · have habs : |x| = x := abs_of_nonneg hx0
      have hhalf' : 1 / 2 < x := by linarith
      have hcoe : ((x : ℝ) : Circle) = (((x - 1 : ℝ) : Circle)) := by
        have : ((x - (x - 1) : ℝ) : Circle) = 0 := by
          rw [sub_sub_cancel]; exact AddCircle.coe_period (1 : ℝ)
        exact sub_eq_zero.1 (by rwa [← QuotientAddGroup.mk_sub])
      rw [hcoe, norm_coe_eq_abs_of_abs_le_half (by rw [abs_le]; constructor <;> linarith),
        abs_of_neg (by linarith), habs]
      ring
    · have habs : |x| = -x := abs_of_neg hx0
      have hhalf' : x < -(1 / 2) := by linarith
      have hcoe : ((x : ℝ) : Circle) = (((x + 1 : ℝ) : Circle)) := by
        have : (((x + 1) - x : ℝ) : Circle) = 0 := by
          rw [add_sub_cancel_left]; exact AddCircle.coe_period (1 : ℝ)
        exact (sub_eq_zero.1 (by rwa [← QuotientAddGroup.mk_sub])).symm
      rw [hcoe, norm_coe_eq_abs_of_abs_le_half (by rw [abs_le]; constructor <;> linarith),
        abs_of_pos (by linarith), habs]
      ring

theorem dist_le_half (u v : Circle) : dist u v ≤ 1 / 2 := by
  obtain ⟨a, ha0, ha1, rfl⟩ := exists_rep_Ico01 u
  obtain ⟨b, hb0, hb1, rfl⟩ := exists_rep_Ico01 v
  rw [dist_coe_eq_min ha0 ha1 hb0 hb1]
  rcases le_or_gt |a - b| (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem dist_zero_half : dist ((0 : ℝ) : Circle) (((1 / 2 : ℝ) : Circle)) = 1 / 2 := by
  rw [dist_coe_eq_min (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem zero_ne_half : ((0 : ℝ) : Circle) ≠ (((1 / 2 : ℝ) : Circle)) := by
  intro h
  have := dist_zero_half
  rw [h, dist_self] at this
  norm_num at this

/-! ### Clique-cover upper bounds and `{0, 1/2}^m` lower bounds -/

theorem card_le_of_clique_cover {V : Type*} {G : SimpleGraph V} {K m : ℕ}
    (c : V → Fin K) (hc : ∀ u v, u ≠ v → c u = c v → G.Adj u v)
    (S : Finset (Fin m → V)) (hS : (strongPow G m).IsIndepSet (S : Set (Fin m → V))) :
    S.card ≤ K ^ m := by
  let f : (Fin m → V) → (Fin m → Fin K) := fun x r => c (x r)
  have hf_inj : Set.InjOn f (S : Set (Fin m → V)) := by
    intro x hx y hy hxy
    by_contra hne
    have hadj : (strongPow G m).Adj x y := by
      refine ⟨hne, fun r => ?_⟩
      by_cases hxr : x r = y r
      · exact Or.inl hxr
      · exact Or.inr (hc (x r) (y r) hxr (congrFun hxy r))
    exact hS hx hy hne hadj
  have hle : (S.image f).card ≤ Fintype.card (Fin m → Fin K) := Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hf_inj, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

theorem arcCover_openCircle {x : ℝ} (hx : 0 < x) :
    ∃ c : Circle → Fin (Nat.ceil x),
      ∀ u v : Circle, u ≠ v → c u = c v → (openCircleGraph x).Adj u v := by
  classical
  set K : ℕ := Nat.ceil x
  have hK_pos : 0 < K := Nat.ceil_pos.2 hx
  have hK_ge : x ≤ (K : ℝ) := Nat.le_ceil x
  let rep : Circle → ℝ := fun u => (exists_rep_Ico01 u).choose
  have hrep : ∀ u, 0 ≤ rep u ∧ rep u < 1 ∧ ((rep u : ℝ) : Circle) = u :=
    fun u => (exists_rep_Ico01 u).choose_spec
  let c : Circle → Fin K := fun u =>
    ⟨Nat.floor ((K : ℝ) * rep u), by
      have h1 : (K : ℝ) * rep u < (K : ℝ) := by
        calc (K : ℝ) * rep u < (K : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (hrep u).2.1 (by exact_mod_cast hK_pos)
          _ = (K : ℝ) := mul_one _
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) (hrep u).1)).2 h1⟩
  refine ⟨c, fun u v huv hcu => ⟨huv, ?_⟩⟩
  have hfl : Nat.floor ((K : ℝ) * rep u) = Nat.floor ((K : ℝ) * rep v) := congrArg Fin.val hcu
  set j : ℕ := Nat.floor ((K : ℝ) * rep u)
  have hu_lo : (j : ℝ) ≤ (K : ℝ) * rep u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hrep u).1)
  have hu_hi : (K : ℝ) * rep u < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv_lo : (j : ℝ) ≤ (K : ℝ) * rep v := by
    rw [hfl]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hrep v).1)
  have hv_hi : (K : ℝ) * rep v < (j : ℝ) + 1 := by rw [hfl]; exact Nat.lt_floor_add_one _
  have hdiff : |(K : ℝ) * (rep u - rep v)| < 1 := by
    rw [mul_sub, abs_lt]; constructor <;> linarith
  have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have habs : |rep u - rep v| < 1 / (K : ℝ) := by
    rw [abs_mul, abs_of_pos hK_rpos] at hdiff
    rwa [lt_div_iff₀ hK_rpos, mul_comm]
  calc dist u v
      = dist ((rep u : ℝ) : Circle) ((rep v : ℝ) : Circle) := by rw [(hrep u).2.2, (hrep v).2.2]
    _ ≤ |rep u - rep v| := dist_coe_le_abs _ _
    _ < 1 / (K : ℝ) := habs
    _ ≤ 1 / x := one_div_le_one_div_of_le hx hK_ge

theorem indepSet_card_openCircle_le {x : ℝ} (hx : 0 < x) {m : ℕ}
    (S : Finset (Fin m → Circle)) (hS : (strongPow (openCircleGraph x) m).IsIndepSet (S : Set _)) :
    S.card ≤ (Nat.ceil x) ^ m := by
  obtain ⟨c, hc⟩ := arcCover_openCircle hx
  exact card_le_of_clique_cover c hc S hS

theorem indepSet_card_closedCircle_le {x : ℝ} (hx : 0 < x) {m : ℕ}
    (S : Finset (Fin m → Circle)) (hS : (strongPow (closedCircleGraph x) m).IsIndepSet (S : Set _)) :
    S.card ≤ (Nat.ceil x) ^ m := by
  obtain ⟨c, hc⟩ := arcCover_openCircle hx
  exact card_le_of_clique_cover (G := closedCircleGraph x) c
    (fun u v huv h => ⟨huv, (hc u v huv h).2.le⟩) S hS

theorem indepNum_bddAbove_of_bound {V : Type*} {G : SimpleGraph V} {B : ℕ}
    (hB : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ B) :
    BddAbove {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V)} :=
  ⟨B, fun _ ⟨S, hEq, hS⟩ => hEq ▸ hB S hS⟩

theorem indepNum_le_of_bound {V : Type*} [Nonempty V] {G : SimpleGraph V} {B : ℕ}
    (hB : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ B) :
    indepNum G ≤ B := by
  unfold indepNum
  let v₀ : V := Classical.arbitrary V
  refine csSup_le ⟨1, {v₀}, rfl, fun a ha b hb hne => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hne⟩ ?_
  rintro n ⟨S, rfl, hS⟩
  exact hB S hS

theorem indepNum_openCircle_le {x : ℝ} (hx : 0 < x) (m : ℕ) :
    indepNum (strongPow (openCircleGraph x) m) ≤ (Nat.ceil x) ^ m :=
  indepNum_le_of_bound (indepSet_card_openCircle_le hx)

theorem indepNum_closedCircle_le {x : ℝ} (hx : 0 < x) (m : ℕ) :
    indepNum (strongPow (closedCircleGraph x) m) ≤ (Nat.ceil x) ^ m :=
  indepNum_le_of_bound (indepSet_card_closedCircle_le hx)

theorem exists_indepSet_of_indepNum {V : Type*} [Nonempty V] {G : SimpleGraph V} {B : ℕ}
    (hB : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ B) :
    ∃ S : Finset V, S.card = indepNum G ∧ G.IsIndepSet (S : Set V) := by
  let v₀ : V := Classical.arbitrary V
  have hne : {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V)}.Nonempty :=
    ⟨1, {v₀}, rfl, fun a ha b hb hne => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hne⟩
  exact Nat.sSup_mem hne (indepNum_bddAbove_of_bound hB)

theorem two_pow_le_indepNum_circle {G : SimpleGraph Circle} {B m : ℕ}
    (hB : ∀ S : Finset (Fin m → Circle), (strongPow G m).IsIndepSet (S : Set _) → S.card ≤ B)
    (h0h : ¬ G.Adj ((0 : ℝ) : Circle) (((1 / 2 : ℝ) : Circle))) :
    2 ^ m ≤ indepNum (strongPow G m) := by
  classical
  let f : (Fin m → Bool) → (Fin m → Circle) := fun b r =>
    if b r then (((1 / 2 : ℝ) : Circle)) else ((0 : ℝ) : Circle)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    ext r
    have hr := congrFun h r
    dsimp only [f] at hr
    cases h1 : b₁ r <;> cases h2 : b₂ r <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hr
    · rfl
    · exact absurd hr zero_ne_half
    · exact absurd hr.symm zero_ne_half
    · rfl
  let S : Finset (Fin m → Circle) := Finset.univ.image f
  have hcard : S.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hind : (strongPow G m).IsIndepSet (S : Set _) := by
    rintro _ hxS _ hyS hxy hadj
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.1 hxS
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.1 hyS
    have hbne : b₁ ≠ b₂ := fun h => hxy (congrArg f h)
    have hex : ∃ r : Fin m, b₁ r ≠ b₂ r := by
      by_contra hall; push Not at hall; exact hbne (funext hall)
    obtain ⟨r, hr⟩ := hex
    rcases hadj.2 r with heq | hadjr
    · dsimp only [f] at heq
      cases h1 : b₁ r <;> cases h2 : b₂ r <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq hr
      · exact hr rfl
      · exact zero_ne_half heq
      · exact zero_ne_half heq.symm
      · exact hr rfl
    · dsimp only [f] at hadjr
      cases h1 : b₁ r <;> cases h2 : b₂ r <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hadjr hr
      · exact hr rfl
      · exact h0h hadjr
      · exact h0h (G.symm.symm _ _ hadjr)
      · exact hr rfl
  exact le_csSup (indepNum_bddAbove_of_bound hB) ⟨S, hcard, hind⟩

theorem two_pow_le_indepNum_openCircle {x : ℝ} (hx : 2 ≤ x) (m : ℕ) :
    2 ^ m ≤ indepNum (strongPow (openCircleGraph x) m) :=
  two_pow_le_indepNum_circle (indepSet_card_openCircle_le (by linarith : 0 < x)) fun h => by
    have hle : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
    have hlt := h.2
    rw [dist_zero_half] at hlt
    linarith

theorem two_pow_le_indepNum_closedCircle {x : ℝ} (hx : 2 < x) (m : ℕ) :
    2 ^ m ≤ indepNum (strongPow (closedCircleGraph x) m) :=
  two_pow_le_indepNum_circle (indepSet_card_closedCircle_le (by linarith : 0 < x)) fun h => by
    have hlt : 1 / x < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hx
    have hle := h.2
    rw [dist_zero_half] at hle
    linarith

/-! ### `shannonCap` lower bounds from finite powers -/

theorem le_shannonCap_of_pow {V : Type*} {G : SimpleGraph V} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d : ℕ, 1 ≤ d → (indepNum (strongPow G d) : ℝ) ≤ B ^ d)
    {d N : ℕ} (hd : 1 ≤ d) (hN : N ≤ indepNum (strongPow G d)) :
    ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ shannonCap G := by
  have hbdd : BddAbove {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧
      r = ((indepNum (strongPow G m) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))} := by
    refine ⟨B, ?_⟩
    rintro r ⟨m, hm, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc ((indepNum (strongPow G m) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
        ≤ (B ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (hB m hm) (by positivity)
      _ = B ^ ((m : ℝ) * ((1 : ℝ) / (m : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]
      _ = B := by rw [mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  have hmem : ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤ shannonCap G :=
    le_csSup hbdd ⟨d, hd, rfl⟩
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hN) (by positivity)).trans hmem

theorem le_shannonCap_openCircle {x : ℝ} (hx : 0 < x) {d N : ℕ} (hd : 1 ≤ d)
    (hN : N ≤ indepNum (strongPow (openCircleGraph x) d)) :
    ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ shannonCap (openCircleGraph x) :=
  le_shannonCap_of_pow (Nat.cast_nonneg (Nat.ceil x))
    (fun m _ => by exact_mod_cast indepNum_openCircle_le hx m) hd hN

theorem le_shannonCap_closedCircle {x : ℝ} (hx : 0 < x) {d N : ℕ} (hd : 1 ≤ d)
    (hN : N ≤ indepNum (strongPow (closedCircleGraph x) d)) :
    ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ shannonCap (closedCircleGraph x) :=
  le_shannonCap_of_pow (Nat.cast_nonneg (Nat.ceil x))
    (fun m _ => by exact_mod_cast indepNum_closedCircle_le hx m) hd hN

theorem le_shannonCap_fracGraph {p q d N : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hN : N ≤ indepNum (strongPow (fracGraph p q) d)) :
    ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ shannonCap (fracGraph p q) := by
  have _ : NeZero p := ⟨by omega⟩
  refine le_shannonCap_of_pow (Nat.cast_nonneg p) (fun m _ => ?_) hd hN
  have hle : indepNum (strongPow (fracGraph p q) m) ≤ p ^ m := by
    refine indepNum_le_of_bound fun S _ => ?_
    have := Finset.card_le_univ S
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using this
  exact_mod_cast hle

/-! ### Cohomomorphism `ρ_p : Circle → ZMod p` for rational `x' = p / q` -/

theorem indepNum_openCircle_le_fracGraph {p q d : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    indepNum (strongPow (openCircleGraph ((p : ℝ) / (q : ℝ))) d) ≤
      indepNum (strongPow (fracGraph p q) d) := by
  classical
  have _ : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hx_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := div_pos hp_pos hq_pos
  obtain ⟨S, hScard, hSind⟩ :=
    exists_indepSet_of_indepNum (indepSet_card_openCircle_le hx_pos (m := d))
  let rep : Circle → ℝ := fun u => (exists_rep_Ico01 u).choose
  have hrep : ∀ u, 0 ≤ rep u ∧ rep u < 1 ∧ ((rep u : ℝ) : Circle) = u :=
    fun u => (exists_rep_Ico01 u).choose_spec
  let fl : Circle → ℕ := fun u => Nat.floor ((p : ℝ) * rep u)
  have hfl_lt : ∀ u, fl u < p := fun u =>
    (Nat.floor_lt (mul_nonneg hp_pos.le (hrep u).1)).2
      (by calc (p : ℝ) * rep u < (p : ℝ) * 1 := mul_lt_mul_of_pos_left (hrep u).2.1 hp_pos
            _ = (p : ℝ) := mul_one _)
  let ρ : Circle → ZMod p := fun u => ((fl u : ℕ) : ZMod p)
  have hρ_val : ∀ u, (ρ u).val = fl u := fun u => by
    dsimp only [ρ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hfl_lt u)]
  have hcohom : ∀ u v : Circle, circDist p (ρ u) (ρ v) < q → dist u v < (q : ℝ) / (p : ℝ) := by
    have hdir : ∀ u v : Circle, ((ρ u - ρ v).val : ℕ) < q → dist u v < (q : ℝ) / (p : ℝ) := by
      intro u v hlt
      set a : ℕ := fl u
      set b : ℕ := fl v
      set r : ℕ := (ρ u - ρ v).val
      have ha_lo : (a : ℝ) ≤ (p : ℝ) * rep u := Nat.floor_le (mul_nonneg hp_pos.le (hrep u).1)
      have ha_hi : (p : ℝ) * rep u < (a : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb_lo : (b : ℝ) ≤ (p : ℝ) * rep v := Nat.floor_le (mul_nonneg hp_pos.le (hrep v).1)
      have hb_hi : (p : ℝ) * rep v < (b : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsub_mod : ((a : ZMod p) - (b : ZMod p)).val = r := rfl
      rw [← (hrep u).2.2, ← (hrep v).2.2, dist_coe_eq_min (hrep u).1 (hrep u).2.1
        (hrep v).1 (hrep v).2.1]
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · have hab : a = b := by
          have h0 : (a : ZMod p) - (b : ZMod p) = 0 := (ZMod.val_eq_zero _).1 hr0
          have heq : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.1 h0
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hfl_lt u),
            Nat.mod_eq_of_lt (hfl_lt v)] at hv
          exact hv
        have habs : |(p : ℝ) * (rep u - rep v)| < 1 := by
          rw [hab] at ha_lo ha_hi
          rw [mul_sub, abs_lt]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hp_pos] at habs
        have hlt1 : |rep u - rep v| < (q : ℝ) / (p : ℝ) := by
          rw [lt_div_iff₀ hp_pos, mul_comm]
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith
        exact lt_of_le_of_lt (min_le_left _ _) hlt1
      · rcases le_or_gt b a with hba | hab
        · have hr_eq : a - b = r := by
            have hcast : ((a - b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := Nat.cast_sub hba
            rw [← hsub_mod, ← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hfl_lt u; omega)]
          have hab_r : (a : ℝ) - (b : ℝ) = (r : ℝ) := by
            have h1 : (a : ℝ) = (b : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : a = b + r)
            linarith
          have hdiff_hi : (p : ℝ) * (rep u - rep v) < (q : ℝ) := by
            have hrq : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show r + 1 ≤ q by omega)
            linarith
          have hdiff_lo : 0 < (p : ℝ) * (rep u - rep v) := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
            linarith
          have hlt1 : |rep u - rep v| < (q : ℝ) / (p : ℝ) := by
            have hpos : 0 < rep u - rep v := (mul_pos_iff_of_pos_left hp_pos).1 hdiff_lo
            rw [abs_of_pos hpos, lt_div_iff₀ hp_pos, mul_comm]
            exact hdiff_hi
          exact lt_of_le_of_lt (min_le_left _ _) hlt1
        · have hr_eq : p + a - b = r := by
            have h1 : b ≤ p + a := by have := hfl_lt v; omega
            have hcast : ((p + a - b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
              rw [Nat.cast_sub h1, Nat.cast_add, ZMod.natCast_self, zero_add]
            have hlt_p : p + a - b < p := by omega
            rw [← hsub_mod, ← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_p]
          have hba_r : (b : ℝ) - (a : ℝ) = (p : ℝ) - (r : ℝ) := by
            have hnat : p + a = b + r := by have := hfl_lt v; omega
            have : (p : ℝ) + (a : ℝ) = (b : ℝ) + (r : ℝ) := by exact_mod_cast hnat
            linarith
          have hrq : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show r + 1 ≤ q by omega)
          have hpos : rep u < rep v := by
            have h1 : (p : ℝ) * rep u < (p : ℝ) * rep v := by
              have hba1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
              linarith
            exact lt_of_mul_lt_mul_left h1 hp_pos.le
          have h1sub : (p : ℝ) * (1 - (rep v - rep u)) < (q : ℝ) := by linarith
          have hlt2 : 1 - |rep u - rep v| < (q : ℝ) / (p : ℝ) := by
            rw [abs_of_neg (sub_neg.2 hpos), neg_sub, lt_div_iff₀ hp_pos, mul_comm]
            exact h1sub
          exact lt_of_le_of_lt (min_le_right _ _) hlt2
    intro u v hcd
    unfold circDist at hcd
    rcases le_or_gt (ρ u - ρ v).val (ρ v - ρ u).val with h | h
    · rw [min_eq_left h] at hcd; exact hdir u v hcd
    · rw [min_eq_right h.le] at hcd; rw [dist_comm]; exact hdir v u hcd
  let ρd : (Fin d → Circle) → (Fin d → ZMod p) := fun x i => ρ (x i)
  have hρd_inj : Set.InjOn ρd (S : Set (Fin d → Circle)) := by
    intro x hx y hy hxy
    by_contra hne
    have hadj : (strongPow (openCircleGraph ((p : ℝ) / (q : ℝ))) d).Adj x y := by
      refine ⟨hne, fun i => ?_⟩
      by_cases hxi : x i = y i
      · exact Or.inl hxi
      · refine Or.inr ⟨hxi, ?_⟩
        rw [one_div_div]
        refine hcohom (x i) (y i) ?_
        have heq : ρ (x i) = ρ (y i) := congrFun hxy i
        rw [heq]; unfold circDist; simp; exact hq
    exact hSind hx hy hne hadj
  have hρd_ind : (strongPow (fracGraph p q) d).IsIndepSet ((S.image ρd : Finset _) : Set _) := by
    rintro _ hxI _ hyI hxy hadj
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hxI
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.1 hyI
    have hne : x ≠ y := fun h => hxy (congrArg ρd h)
    have hadj' : (strongPow (openCircleGraph ((p : ℝ) / (q : ℝ))) d).Adj x y := by
      refine ⟨hne, fun i => ?_⟩
      by_cases hxi : x i = y i
      · exact Or.inl hxi
      · refine Or.inr ⟨hxi, ?_⟩
        rw [one_div_div]
        rcases hadj.2 i with heq | hlt
        · refine hcohom (x i) (y i) ?_
          change ρ (x i) = ρ (y i) at heq
          rw [heq]; unfold circDist; simp; exact hq
        · exact hcohom (x i) (y i) hlt.2
    exact hSind hxS hyS hne hadj'
  have hbdd : BddAbove {n : ℕ | ∃ T : Finset (Fin d → ZMod p), T.card = n ∧
      (strongPow (fracGraph p q) d).IsIndepSet (T : Set _)} :=
    indepNum_bddAbove_of_bound (B := Fintype.card (Fin d → ZMod p)) fun T _ => Finset.card_le_univ T
  rw [← hScard, ← Finset.card_image_of_injOn hρd_inj]
  exact le_csSup hbdd ⟨S.image ρd, rfl, hρd_ind⟩

/-! ### Positivity of `redD n` -/

theorem gRec_pos (n a : ℕ) : 1 ≤ gRec n a := by
  induction h : n - a using Nat.strongRecOn generalizing a with
  | ind d ih =>
    unfold gRec
    split_ifs with hcond
    · refine le_min ?_ ?_
      · have h1 := ih (n - (a + 1)) (by omega) (a + 1) rfl
        omega
      · refine Finset.le_inf' _ _ fun ⟨t, ht⟩ _ => ?_
        have ht2 : 2 ≤ t := (Finset.mem_Icc.1 ht).1
        have h1 := ih (n - (a + t)) (by omega) (a + t) rfl
        exact h1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact le_rfl

theorem redD_pos (n : ℕ) : 1 ≤ redD n := gRec_pos n 1

end CircleProof

end GoodBox
