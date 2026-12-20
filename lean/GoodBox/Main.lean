import GoodBox.KaryMain
import GoodBox.ZhuExcess
import GoodBox.BraceletLift
import GoodBox.TorusEmb
import GoodBox.C5Line
import GoodBox.CircleCors
import GoodBox.BPZMain
import GoodBox.TMGroup

/-!
# Complete Lean 4 formalization of "Higher-arity good-box expansions, strict right-monotonicity on circle
# and fraction graphs, and perturbed P_0-lattices for Shannon capacity", assembled

All 21 numbered theorems, lemmas, propositions, and corollaries of Sections 2–6 (`GoodBox/Spec.lean` and
`GoodBox/Spec2.lean`) are assembled here with zero external premises and only standard axioms:
* Section 2: `lem_comp`, `prop_psi_mt`, `thm_zhu_main`, `cor_zhu_excess`.
* Section 3: `lem_bracelet_lift`, `lem_torus_emb`, `thm_finite_power`, `cor_strict_attained`,
  `cor_dichotomy`, `cor_closed_nonattain`, `prop_c5_line`.
* Section 4: `lem_kary_link`, `lem_kary_down`, `prop_kary_exp`, `thm_kary_main`.
* Section 5: `lem_p0_crit`, `thm_bpz_pert`, `cor_bpz_conj`.
* Section 6: `lem_tm_lex`, `thm_tm_group`, `cor_tm_thresh`.
-/

namespace GoodBox

/-- **Theorem 2.4** (`thm:zhu-main`): higher-arity good-box dimension reduction and Abel certificate. -/
theorem thm_zhu_main : stmt_thm_zhu_main :=
  thm_zhu_main_of lem_kary_link lem_kary_down

/-- **Corollary 2.5** (`cor:zhu-excess`): doubly-exponential gain in capacity excess over Zhu. -/
theorem cor_zhu_excess : stmt_cor_zhu_excess :=
  cor_zhu_excess_of thm_zhu_main

/-- **Theorem 3.5** (`thm:finite-power`): finite-power strict increase on circle and fraction graphs. -/
theorem thm_finite_power : stmt_thm_finite_power :=
  thm_finite_power_of lem_bracelet_lift lem_torus_emb

/-- **Corollary 3.6** (`cor:strict-attained`): strict right-monotonicity at attained points, integers `k ≥ 2`,
and `5/2`. -/
theorem cor_strict_attained : stmt_cor_strict_attained :=
  cor_strict_attained_of thm_finite_power thm_zhu_main

/-- **Corollary 3.7** (`cor:dichotomy`): constancy intervals consist of non-attained points. -/
theorem cor_dichotomy : stmt_cor_dichotomy :=
  cor_dichotomy_of cor_strict_attained

/-- **Corollary 3.8** (`cor:closed-nonattain`): non-attainment for closed circle graphs `E_x^c` (`x > 2`),
sharp at `x = 2`. -/
theorem cor_closed_nonattain : stmt_cor_closed_nonattain :=
  cor_closed_nonattain_of thm_finite_power thm_zhu_main

/-- **Proposition 3.9** (`prop:c5-line`): factor-of-5 bracelet sharpening near `C_5`. -/
theorem prop_c5_line : stmt_prop_c5_line :=
  prop_c5_line_of lem_bracelet_lift

end GoodBox
