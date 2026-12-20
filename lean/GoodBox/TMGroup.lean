import GoodBox.TMReal

/-!
# Section 6: Theorem 6.2 (`GoodBox.thm_tm_group`) and Corollary 6.3 (`GoodBox.cor_tm_thresh`)

Proves:
* `GoodBox.thm_tm_group : GoodBox.stmt_thm_tm_group` (**Theorem 6.2**): order `N_k = 2^{2^k} + 1`,
  exact `L_∞` minimum distance `T_k + 1` of the cyclic doubling-orbit subgroup `G_{2^k}`,
  subgroup independence/capacity bounds `α_grp ≥ N_k` and `Θ_grp ≥ N_k^{1/2^k} > 2`, and strict
  monotonicity `λ_k ↑ τ_TM`;
* `GoodBox.cor_tm_thresh : GoodBox.stmt_cor_tm_thresh` (**Corollary 6.3**): for every rational
  `p / q > 1 / τ_TM`, constructs a scaled subgroup independent set of size `2^{2^k} + 1` in
  `E_{a/b}^{\boxtimes 2^k}` (`a = p N_k`, `b = q N_k`) proving `Θ_grp(E_{a/b}) > 2`.
-/

namespace GoodBox

open Filter Topology

namespace TMProof

/-! ### Subgroup independence number and Shannon capacity helpers for finite abelian groups -/

theorem subgrpIndepNum_le_card {A : Type*} [AddCommGroup A] [Fintype A] (G : SimpleGraph A) :
    subgrpIndepNum G ≤ Fintype.card A := by
  classical
  unfold subgrpIndepNum
  refine csSup_le ⟨1, ⊥, {0}, by simp, rfl, fun a ha b hb hne => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hne⟩ ?_
  rintro n ⟨H, S, -, rfl, -⟩
  exact Finset.card_le_univ S

theorem le_subgrpIndepNum_of_subgroup {A : Type*} [AddCommGroup A] [Fintype A]
    (G : SimpleGraph A) (H : AddSubgroup A) (hind : G.IsIndepSet (H : Set A)) :
    Nat.card H ≤ subgrpIndepNum G := by
  classical
  let S : Finset A := Set.toFinset (H : Set A)
  have hS : (S : Set A) = (H : Set A) := Set.coe_toFinset _
  have hcard : S.card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Set.toFinset_card (H : Set A)
  have hbdd : BddAbove {n : ℕ | ∃ H' : AddSubgroup A, ∃ S' : Finset A,
      (S' : Set A) = (H' : Set A) ∧ S'.card = n ∧ G.IsIndepSet (S' : Set A)} :=
    ⟨Fintype.card A, fun n ⟨_, S', _, hEq, _⟩ => hEq ▸ Finset.card_le_univ S'⟩
  rw [← hcard]
  exact le_csSup hbdd ⟨H, S, hS, rfl, hS.symm ▸ hind⟩

theorem le_subgrpShannonCap_of_pow {a b d N : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hN : N ≤ subgrpIndepNum (strongPow (fracGraph a b) d)) :
    ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ subgrpShannonCap (fracGraph a b) := by
  have _ : NeZero a := ⟨by omega⟩
  have hbdd : BddAbove {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧
      r = ((subgrpIndepNum (strongPow (fracGraph a b) m) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))} := by
    refine ⟨(a : ℝ), ?_⟩
    rintro r ⟨m, hm, rfl⟩
    have hle_nat : subgrpIndepNum (strongPow (fracGraph a b) m) ≤ a ^ m := by
      have hcard := subgrpIndepNum_le_card (strongPow (fracGraph a b) m)
      simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hcard
    have hle_r : (subgrpIndepNum (strongPow (fracGraph a b) m) : ℝ) ≤ (a : ℝ) ^ m := by
      exact_mod_cast hle_nat
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc ((subgrpIndepNum (strongPow (fracGraph a b) m) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
        ≤ ((a : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r (by positivity)
      _ = (a : ℝ) ^ ((m : ℝ) * ((1 : ℝ) / (m : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      _ = (a : ℝ) := by rw [mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  have hmem : ((subgrpIndepNum (strongPow (fracGraph a b) d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤
      subgrpShannonCap (fracGraph a b) :=
    le_csSup hbdd ⟨d, hd, rfl⟩
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hN) (by positivity)).trans hmem

theorem two_lt_pow_add_one_rpow {d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) < (((2 ^ d + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlt : ((2 : ℝ) ^ d) < ((2 ^ d + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (2 : ℝ) = ((2 : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hd_pos.ne',
      Real.rpow_one]
  rw [h2]
  exact Real.rpow_lt_rpow (by positivity) hlt (by positivity)

/-- `circDist N (a - b) 0 = circDist N a b`. -/
theorem circDist_sub_zero (N : ℕ) (a b : ZMod N) : circDist N (a - b) 0 = circDist N a b := by
  unfold circDist
  rw [sub_zero, zero_sub, neg_sub]

/-- A subgroup `H ≤ (ZMod a)^d` with minimum `L_∞` circular distance `≥ b` (`b ≥ 1`) is independent
in `(fracGraph a b)^{\boxtimes d}`. -/
theorem isIndepSet_of_minDist {a b d : ℕ} (hb : 1 ≤ b) (H : AddSubgroup (Fin d → ZMod a))
    (hmin : ∀ g ∈ H, g ≠ 0 → ∃ j : Fin d, b ≤ circDist a (g j) 0) :
    (strongPow (fracGraph a b) d).IsIndepSet (H : Set (Fin d → ZMod a)) := by
  intro x hx y hy hxy hadj
  have hsub_mem : x - y ∈ H := H.sub_mem hx hy
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.2 hxy
  obtain ⟨j, hj⟩ := hmin (x - y) hsub_mem hsub_ne
  rw [Pi.sub_apply, circDist_sub_zero] at hj
  rcases hadj.2 j with heq | hlt
  · rw [heq] at hj
    have h0 : circDist a (y j) (y j) = 0 := by unfold circDist; simp
    omega
  · exact not_lt_of_ge hj hlt.2

theorem tmSubgrp_card (k : ℕ) : Nat.card (tmSubgrp k) = 2 ^ (2 ^ k) + 1 := by
  set d : ℕ := 2 ^ k
  set N : ℕ := 2 ^ d + 1
  have _ : NeZero N := ⟨Nat.succ_ne_zero _⟩
  have hd : 0 < d := Nat.two_pow_pos k
  let gen : Fin d → ZMod N := fun j => ((2 ^ j.1 : ℕ) : ZMod N)
  let φ : ZMod N → tmSubgrp k := fun z => ⟨(z.val : ℤ) • gen, AddSubgroup.mem_zmultiples_iff.2 ⟨z.val, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro z₁ z₂ h
      have h0 := congrArg (fun g : tmSubgrp k => g.1 ⟨0, hd⟩) h
      change ((z₁.val : ℤ) • gen) ⟨0, hd⟩ = ((z₂.val : ℤ) • gen) ⟨0, hd⟩ at h0
      simp only [Pi.smul_apply, gen, pow_zero, Nat.cast_one, zsmul_eq_mul, mul_one,
        Int.cast_natCast, ZMod.natCast_zmod_val] at h0
      exact h0
    · rintro ⟨g, hg⟩
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
      refine ⟨(n : ZMod N), Subtype.ext (funext fun j => ?_)⟩
      change ((n : ZMod N).val : ℤ) • gen j = n • gen j
      simp only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card, ZMod.card]

theorem tmSubgrp_mem_eq_nat_smul (k : ℕ) {g : Fin (2 ^ k) → ZMod (2 ^ (2 ^ k) + 1)}
    (hg : g ∈ tmSubgrp k) (hg0 : g ≠ 0) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ 2 ^ (2 ^ k) ∧
      ∀ j : Fin (2 ^ k), g j = ((2 ^ j.1 * u : ℕ) : ZMod (2 ^ (2 ^ k) + 1)) := by
  set d : ℕ := 2 ^ k
  set N : ℕ := 2 ^ d + 1
  have _ : NeZero N := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
  set u : ℕ := (n : ZMod N).val
  have hu_lt : u < N := ZMod.val_lt _
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    have hn0 : (n : ZMod N) = 0 := (ZMod.val_eq_zero _).1 hu0
    apply hg0
    ext j
    simp [Pi.smul_apply, zsmul_eq_mul, hn0]
  refine ⟨u, hu_pos, Nat.lt_succ_iff.1 hu_lt, fun j => ?_⟩
  simp only [Pi.smul_apply, zsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← ZMod.natCast_zmod_val (n : ZMod N), mul_comm]

end TMProof

open TMProof

/-- **Theorem 6.2** (`thm:tm-group`): exact order `N_k = 2^{2^k} + 1` and `L_∞` minimum distance
`T_k + 1` of `G_{2^k}`, subgroup independence/capacity bounds, and strict monotonicity
`λ_k ↑ τ_TM`. -/
theorem thm_tm_group : stmt_thm_tm_group := by
  refine ⟨?_, tm_lam_step, tm_lam_tendsto⟩
  intro k hk
  set d : ℕ := 2 ^ k
  set N : ℕ := 2 ^ d + 1
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcard : Nat.card (tmSubgrp k) = N := tmSubgrp_card k
  have hmin_ge : ∀ g ∈ tmSubgrp k, g ≠ 0 → ∃ j : Fin d, tmVal k + 1 ≤ circDist N (g j) 0 := by
    intro g hg hg0
    obtain ⟨u, hu1, hu2, hgj⟩ := tmSubgrp_mem_eq_nat_smul k hg hg0
    set W := binAntiWord d u
    have hW_anti : wordShift W (d : ℤ) = wordComp W := wordShift_binAntiWord_anti hd
    obtain ⟨r, hr_lt, hr0, hrlex⟩ := (lem_tm_lex k).2 W hW_anti
    have hreal_le : realVal (tmWord k) ≤ realVal (wordShift W (r : ℤ)) :=
      realVal_le_of_rayLexLe (wordShift_tmWord_anti k) hrlex
    by_cases hrd : r < d
    · refine ⟨⟨r, hrd⟩, ?_⟩
      obtain ⟨-, hcd⟩ := circDist_binAntiWord hd hu1 hu2 r
      rw [ite_eq_left hr0] at hcd
      rw [hgj ⟨r, hrd⟩]
      have h1 : ((tmVal k + 1 : ℕ) : ℝ) / (N : ℝ) ≤
          (circDist N ((2 ^ r * u : ℕ) : ZMod N) 0 : ℝ) / (N : ℝ) := by
        rw [hcd, ← realVal_tmWord k]; exact hreal_le
      have h2 : ((tmVal k + 1 : ℕ) : ℝ) ≤ (circDist N ((2 ^ r * u : ℕ) : ZMod N) 0 : ℝ) :=
        (div_le_div_iff_of_pos_right hNpos).1 h1
      exact_mod_cast h2
    · set j : ℕ := r - d
      have hj_lt : j < d := by omega
      have hr_eq : r = j + d := by omega
      have hj_true : wordShift W (j : ℤ) 0 = true := by
        have hcomp : wordShift W (r : ℤ) = wordComp (wordShift W (j : ℤ)) := by
          rw [hr_eq, Nat.cast_add, add_comm (j : ℤ), ← wordShift_add, wordShift_binAntiWord_anti hd,
            wordShift_comp]
        have := congrFun hcomp 0
        rw [hr0] at this
        unfold wordComp at this
        cases h : wordShift W (j : ℤ) 0
        · rw [h] at this; exact Bool.noConfusion this
        · rfl
      refine ⟨⟨j, hj_lt⟩, ?_⟩
      obtain ⟨-, hcd⟩ := circDist_binAntiWord hd hu1 hu2 j
      rw [ite_eq_right (by rw [hj_true]; decide), ← hr_eq] at hcd
      rw [hgj ⟨j, hj_lt⟩]
      have h1 : ((tmVal k + 1 : ℕ) : ℝ) / (N : ℝ) ≤
          (circDist N ((2 ^ j * u : ℕ) : ZMod N) 0 : ℝ) / (N : ℝ) := by
        rw [hcd, ← realVal_tmWord k]; exact hreal_le
      have h2 : ((tmVal k + 1 : ℕ) : ℝ) ≤ (circDist N ((2 ^ j * u : ℕ) : ZMod N) 0 : ℝ) :=
        (div_le_div_iff_of_pos_right hNpos).1 h1
      exact_mod_cast h2
  have hmin_eq : ∃ g ∈ tmSubgrp k, g ≠ 0 ∧ ∀ j : Fin d, circDist N (g j) 0 ≤ tmVal k + 1 := by
    have _ : NeZero N := ⟨Nat.succ_ne_zero _⟩
    let u : ℕ := tmVal k + 1
    have hu1 : 1 ≤ u := Nat.succ_pos _
    have hu2 : u ≤ 2 ^ d := tmVal_lt_two_pow k
    let gen : Fin d → ZMod N := fun j => ((2 ^ j.1 : ℕ) : ZMod N)
    let g : Fin d → ZMod N := (u : ℤ) • gen
    have hg_mem : g ∈ tmSubgrp k := AddSubgroup.mem_zmultiples_iff.2 ⟨u, rfl⟩
    have hg_j : ∀ j : Fin d, g j = ((2 ^ j.1 * u : ℕ) : ZMod N) := fun j => by
      dsimp only [g, gen]
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      ring
    have hg_ne : g ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hd⟩
      rw [hg_j ⟨0, hd⟩, pow_zero, one_mul, Pi.zero_apply] at this
      have hv := congrArg ZMod.val this
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : u < N), ZMod.val_zero] at hv
      omega
    refine ⟨g, hg_mem, hg_ne, fun j => ?_⟩
    obtain ⟨hr0, hcd⟩ := circDist_binAntiWord hd hu1 hu2 j.1
    rw [binAntiWord_tmVal k] at hr0 hcd
    set r : ℕ := if wordShift (tmWord k) (j.1 : ℤ) 0 = false then j.1 else j.1 + d
    have hlex : rayLexLe (wordShift (tmWord k) (r : ℤ)) (tmWord k) := (lem_tm_lex k).1 (r : ℤ) hr0
    have hr_anti : wordShift (wordShift (tmWord k) (r : ℤ)) (d : ℤ) =
        wordComp (wordShift (tmWord k) (r : ℤ)) := by
      have hd_cast : (d : ℤ) = (2 ^ k : ℤ) := by dsimp only [d]; push_cast; rfl
      rw [wordShift_add, add_comm, ← wordShift_add, hd_cast, wordShift_tmWord_anti k, wordShift_comp]
    have hreal_le : realVal (wordShift (tmWord k) (r : ℤ)) ≤ realVal (tmWord k) :=
      realVal_le_of_rayLexLe hr_anti hlex
    rw [hg_j j]
    have h1 : (circDist N ((2 ^ j.1 * u : ℕ) : ZMod N) 0 : ℝ) / (N : ℝ) ≤
        ((tmVal k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [hcd, ← realVal_tmWord k]; exact hreal_le
    have h2 : (circDist N ((2 ^ j.1 * u : ℕ) : ZMod N) 0 : ℝ) ≤ ((tmVal k + 1 : ℕ) : ℝ) :=
      (div_le_div_iff_of_pos_right hNpos).1 h1
    exact_mod_cast h2
  have hindep : N ≤ subgrpIndepNum (strongPow (fracGraph N (tmVal k + 1)) d) := by
    conv_lhs => rw [← hcard]
    exact le_subgrpIndepNum_of_subgroup _ (tmSubgrp k)
      (isIndepSet_of_minDist (Nat.succ_pos _) (tmSubgrp k) hmin_ge)
  exact ⟨hcard, hmin_ge, hmin_eq, hindep, two_lt_pow_add_one_rpow hd,
    le_subgrpShannonCap_of_pow (Nat.succ_pos _) hd hindep⟩

/-- **Corollary 6.3** (`cor:tm-thresh`): for every rational `p / q > 1 / τ_TM`, there exists
`k ≥ 1` such that `a = p(2^{2^k} + 1)`, `b = q(2^{2^k} + 1)` satisfy
`α_grp(E_{a/b}^{\boxtimes 2^k}) ≥ 2^{2^k} + 1` and `Θ_grp(E_{a/b}) ≥ (2^{2^k} + 1)^{1/2^k} > 2`. -/
theorem cor_tm_thresh : stmt_cor_tm_thresh := by
  intro p q hp hq hrat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqp_lt : (q : ℝ) / (p : ℝ) < tmConst := by
    rw [div_lt_div_iff₀ tmConst_pos hq_pos, one_mul] at hrat
    rwa [div_lt_iff₀ hp_pos, mul_comm]
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tm_lam_tendsto.eventually (lt_mem_nhds hqp_lt))
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hlam : (q : ℝ) / (p : ℝ) < ((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ) :=
    hK k (le_max_left K 1)
  set d : ℕ := 2 ^ k
  set N : ℕ := 2 ^ d + 1
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqN_le : q * N ≤ p * (tmVal k + 1) := by
    have h1 : (q : ℝ) * (N : ℝ) < (p : ℝ) * ((tmVal k + 1 : ℕ) : ℝ) := by
      rwa [div_lt_div_iff₀ hp_pos hNpos, mul_comm ((tmVal k + 1 : ℕ) : ℝ)] at hlam
    have h2 : q * N < p * (tmVal k + 1) := by exact_mod_cast h1
    exact h2.le
  obtain ⟨hcard, hmin_ge, -, -, -, -⟩ := thm_tm_group.1 k hk1
  have _ : NeZero N := ⟨Nat.succ_ne_zero _⟩
  have _ : NeZero (p * N) := ⟨Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _)⟩
  -- Injective scaling homomorphism `η : ZMod N →+ ZMod (p * N)`, `x ↦ p * x.val mod (p * N)`.
  let η : ZMod N →+ ZMod (p * N) :=
    { toFun := fun x => ((p * x.val : ℕ) : ZMod (p * N))
      map_zero' := by simp
      map_add' := fun x y => by
        rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
        have hxy : (x + y).val ≡ x.val + y.val [MOD N] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        simpa only [Nat.mul_add] using hxy.mul_left' p }
  have hη_val : ∀ x : ZMod N, (η x).val = p * x.val := fun x => by
    change ((p * x.val : ℕ) : ZMod (p * N)).val = p * x.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hp)]
  have hη_inj : Function.Injective η := fun x y h => by
    have hv := congrArg ZMod.val h
    rw [hη_val, hη_val] at hv
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left hp hv)
  have hη_dist : ∀ x : ZMod N, circDist (p * N) (η x) 0 = p * circDist N x 0 := fun x => by
    unfold circDist
    rw [sub_zero, zero_sub, sub_zero, zero_sub, ← map_neg, hη_val x, hη_val (-x)]
    rcases le_total x.val (-x).val with hle | hle
    · rw [min_eq_left hle, min_eq_left (Nat.mul_le_mul_left p hle)]
    · rw [min_eq_right hle, min_eq_right (Nat.mul_le_mul_left p hle)]
  let ηd : (Fin d → ZMod N) →+ (Fin d → ZMod (p * N)) :=
    { toFun := fun g j => η (g j)
      map_zero' := funext fun _ => map_zero η
      map_add' := fun g₁ g₂ => funext fun j => map_add η (g₁ j) (g₂ j) }
  have hηd_inj : Function.Injective ηd := fun g₁ g₂ h =>
    funext fun j => hη_inj (congrFun h j)
  let H : AddSubgroup (Fin d → ZMod (p * N)) := (tmSubgrp k).map ηd
  have hH_card : Nat.card H = N := by
    let e : tmSubgrp k ≃ H :=
      { toFun := fun g => ⟨ηd g.1, ⟨g.1, g.2, rfl⟩⟩
        invFun := fun h => ⟨h.2.choose, h.2.choose_spec.1⟩
        left_inv := fun g => Subtype.ext (hηd_inj (by
          have hs := (show ∃ x ∈ tmSubgrp k, ηd x = ηd g.1 from ⟨g.1, g.2, rfl⟩).choose_spec.2
          exact hs))
        right_inv := fun h => Subtype.ext h.2.choose_spec.2 }
    rw [← Nat.card_congr e, hcard]
  have hH_min : ∀ y ∈ H, y ≠ 0 → ∃ j : Fin d, q * N ≤ circDist (p * N) (y j) 0 := by
    rintro _ ⟨g, hg, rfl⟩ hy0
    have hg0 : g ≠ 0 := fun h0 => hy0 (by rw [h0, map_zero])
    obtain ⟨j, hj⟩ := hmin_ge g hg hg0
    refine ⟨j, ?_⟩
    change q * N ≤ circDist (p * N) (η (g j)) 0
    rw [hη_dist (g j)]
    exact hqN_le.trans (Nat.mul_le_mul_left p hj)
  have hindep : N ≤ subgrpIndepNum (strongPow (fracGraph (p * N) (q * N)) d) := by
    conv_lhs => rw [← hH_card]
    exact le_subgrpIndepNum_of_subgroup _ H
      (isIndepSet_of_minDist (Nat.mul_pos hq (Nat.succ_pos _)) H hH_min)
  refine ⟨k, hk1, hindep, two_lt_pow_add_one_rpow hd,
    le_subgrpShannonCap_of_pow (Nat.mul_pos hp (Nat.succ_pos _)) hd hindep⟩

end GoodBox
