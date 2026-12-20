import GoodBox.Main
import GoodBox.ZhuRem
import GoodBox.ZhuCert
import GoodBox.RemLX
import GoodBox.CorStrictSeq
import GoodBox.BPZGaps

/-!
# Extended Lean 4 formalization of "Higher-arity good-box expansions, strict right-monotonicity on circle
# and fraction graphs, and perturbed P_0-lattices for Shannon capacity", assembled

Extends `GoodBox.Main` (all 21 numbered results of Sections 2–6) with the 5 remaining certified bounds,
remarks, and inline comparison theorems of `GoodBox/Spec3.lean` (total 26 theorems, zero external premises
for 25/26 and right-continuity of `Θ` on `ℚ_{≥ 2}` as a named premise for Corollary 3.6's decreasing sequence):
* `GoodBox.thm_zhu_concrete`: exact `redD 7 = 18`, `gRec2 n 1 < (9/10) r_n` (`n ≥ 121`), `d_n ≤
  (9374870000731/10610272491227) r_n < 0.8836 r_n` and Corollary 2.5 excess `> 2^{0.116 r_n}` (`n ≥ 3000`).
* `GoodBox.rem_zhu_limits`: Remark 2.6 (`g_n(a) ≥ f_{n+1}(a + 1)`, `d_n > r_n / 2`, tight slope `2t/(t − 1)`).
* `GoodBox.rem_lx`: Remark 3.3 (Luo–Xu diameter Ramsey lower bound `L_r(d) ≥ n` for every `r ≥ 2`).
* `GoodBox.cor_strict_seq`: Corollary 3.6 decreasing rational sequence `r_j ↘ a/b` (including Lovász's
  `Θ(C_5) = √5`).
* `GoodBox.bpz_thm17_gaps`: both inline `[BPZ25, Theorem 1.7]` comparison theorems after Theorem 4.6 and
  Corollary 5.3.
-/
