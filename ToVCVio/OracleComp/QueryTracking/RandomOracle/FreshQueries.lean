/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# Fresh distinct queries to the lazy random oracle are independent uniforms

The lazily sampled random oracle `randomOracle` answers a point absent from its cache with a
fresh uniform draw. So querying it on a list of distinct, uncached points and then running a
continuation that does not touch the oracle is the same computation as drawing that many
independent uniform values. Candidate for upstream VCVio, next to
`VCVio/OracleComp/QueryTracking/RandomOracle/Basic.lean`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace randomOracle

/-- Let `pts = x₁, …, x_q` be distinct points (`hnd`), none of them in the cache `c` (`hfresh`).
Querying the lazy random oracle at `x₁, …, x_q` from cache `c` and passing the answers to an
oracle-free `body` is the same computation as running `body` on `q` independent uniform samples
from `R`. -/
theorem run'_mapM_randomOracle_fresh {D R β : Type} [DecidableEq D] [SampleableType R]
    (pts : List D) (c : (D →ₒ R).QueryCache)
    (hnd : pts.Nodup) (hfresh : ∀ t ∈ pts, c t = none)
    (body : List R → ProbComp β) :
    ((pts.mapM (fun t => ((D →ₒ R).randomOracle t)) >>= fun vs =>
        liftM (body vs) : StateT ((D →ₒ R).QueryCache) ProbComp β)).run' c =
      pts.mapM (fun _ => ($ᵗ R : ProbComp R)) >>= body := by
  rw [StateT.run'_bind_liftM, StateT.run'_eq]
  exact congrArg (· >>= body)
    (fst_map_run_list_mapM_of_fresh id pts (by simpa only [List.map_id] using hnd) c hfresh)

end randomOracle
