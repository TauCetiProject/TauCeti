/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.RepresentationTheory.Semisimple.TraceForm
import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.Ultrametric
import TauCeti.RepresentationTheory.OfModule

/-!
# Relations and annihilating polynomials at limits of traces

Let `O` be a commutative semiring mapping into the closed unit ball of an ultrametric normed
commutative ring `K`, and let `G` be a monoid. Uniform convergence on `G` of linear combinations of
traces of matrix representations `ρ η i` to a scalar multiple of the trace of `r` extends uniformly
to `MonoidAlgebra O G` (`eventually_trace_sub_sum_mem_closedBall`).

When `r` has nondegenerate trace pairing on `Submodule.span K (Set.range r)` (in particular for any
semisimple matrix representation over a characteristic-zero field via
`TauCeti.RepresentationTheory.Semisimple.TraceForm` and
`MonoidHom.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`) and `F` is a nontrivial filter,
`K`-linear relations among the `MonoidAlgebra.lift` images of elements of `MonoidAlgebra O G` in
each `ρ θ i`, with coefficients whose weighted traces converge uniformly along `F` and whose lifted
limit combination yields a `θ`-independent matrix `M` in `r`, force `M = 0`
(`matrix_eq_zero_of_trace_limit_relation`). Directly from pointwise trace convergence (with no
coefficient ring, norm, or ultrametric assumption), annihilating polynomials of bounded degree pass
to pointwise trace limits (`aeval_eq_zero_of_trace_limit`,
`aeval_eq_zero_of_trace_limit_semisimple`).

## References

* L. Berger, *Limites de représentations cristallines*, Compositio Math. 140 (2004), 1473–1498;
  T. Liu, *Torsion p-adic Galois representations and a conjecture of Fontaine*, Ann. Sci. ENS 40
  (2007), 633–674; P. Wake and C. Wang-Erickson, *Deformation conditions for pseudorepresentations*,
  Forum Math. Sigma 7 (2019).
* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Limit/TraceLimit.lean`
  (`New.GaloisRep.eventually_trace_sub_sum_mem_closedBall`,
  `New.GaloisRep.matrix_eq_zero_of_relation_of_limit`,
  `New.GaloisRep.IsTraceLimit.eq_zero_of_relation`).
-/

public section
open Filter Finset Matrix Metric MonoidAlgebra Polynomial Submodule
namespace TauCeti.RepresentationTheory
section UltrametricTraceLimit

variable {O K G I m : Type*} [CommSemiring O] [NormedCommRing K] [IsUltrametricDist K] [Algebra O K]
  [Monoid G] [Fintype m] [DecidableEq m] {ι : I → Type*} [∀ η, Fintype (ι η)]
  {n : (η : I) → ι η → Type*} [∀ η i, Fintype (n η i)] [∀ η i, DecidableEq (n η i)]
  {F : Filter I} {r : G →* Matrix m m K}
  {ρ : (η : I) → (i : ι η) → G →* Matrix (n η i) (n η i) K} {a : (η : I) → ι η → K}

/-- Uniform convergence of linear combinations of traces on `G` extends uniformly to
`MonoidAlgebra O G`, provided `algebraMap O K` lands in the closed unit ball of `K`. -/
theorem eventually_trace_sub_sum_mem_closedBall
    (hO : ∀ c : O, ‖algebraMap O K c‖ ≤ 1) {b : K}
    (h_conv : TendstoUniformly (fun η g ↦ ∑ i : ι η, a η i * (ρ η i g).trace)
      (fun g ↦ b * (r g).trace) F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : MonoidAlgebra O G,
      b * (MonoidAlgebra.lift O (Matrix m m K) G r y).trace -
        ∑ i : ι η, a η i * (MonoidAlgebra.lift O (Matrix (n η i) (n η i) K) G (ρ η i) y).trace ∈
        closedBall 0 ε := by
  filter_upwards [tendstoUniformly_iff.mp h_conv ε hε] with η hη y
  rw [mem_closedBall_zero_iff]
  let reg : Representation O G (MonoidAlgebra O G) := Representation.ofModule' (MonoidAlgebra O G)
  let D : MonoidAlgebra O G →ₛₗ[algebraMap O K] K :=
    { toFun := fun z ↦ b * (MonoidAlgebra.lift O (Matrix m m K) G r z).trace -
        ∑ i : ι η, a η i * (MonoidAlgebra.lift O (Matrix (n η i) (n η i) K) G (ρ η i) z).trace
      map_add' := fun x z ↦ by
        simp only [map_add, Matrix.trace_add, mul_add, sum_add_distrib]; ring
      map_smul' := fun c x ↦ by
        simp only [map_smul, Matrix.trace_smul]
        simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, mul_sub, mul_sum]
        exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring) }
  have hact : reg.asAlgebraHom y 1 = y := by
    simp [reg, TauCeti.Representation.asAlgebraHom_ofModule'_apply]
  have hbound := Representation.norm_map_asAlgebraHom_apply_le_of_isUltrametricDist reg y 1 D
    (fun g _ ↦ hO _) (fun g ↦ by
      simpa [D, reg, TauCeti.Representation.ofModule'_apply, MonoidAlgebra.lift_single,
        ← dist_eq_norm] using (hη g).le)
  simpa [D, hact] using hbound

/-- Let `O` be a commutative semiring with `algebraMap O K` landing in the closed unit ball of an
ultrametric normed commutative ring `K`, let `F` be a nontrivial filter (`[F.NeBot]`), and suppose
`r` has nondegenerate trace pairing on `Submodule.span K (Set.range r)`. If for every `θ` and `i`
the `MonoidAlgebra.lift` images of `y θ l : MonoidAlgebra O G` satisfy
`∑ l ∈ S, c l θ i • MonoidAlgebra.lift O _ G (ρ θ i) (y θ l) = 0`, for each `l ∈ S` the weighted
traces `∑ i, a η i * c l η i * (ρ η i ·).trace` converge uniformly along `F` to
`b l * (r ·).trace`, and the lifted limit combination
`∑ l ∈ S, b l • MonoidAlgebra.lift O _ G r (y θ l)` equals a `θ`-independent matrix `M`, then
`M = 0`. -/
theorem matrix_eq_zero_of_trace_limit_relation {α : Type*}
    (hO : ∀ c : O, ‖algebraMap O K c‖ ≤ 1) [F.NeBot]
    (hr_nondeg : ∀ M ∈ Submodule.span K (Set.range r), (∀ g : G, (M * r g).trace = 0) → M = 0)
    (S : Finset α) {b : α → K} {c : α → (η : I) → ι η → K}
    (h_conv : ∀ l ∈ S, TendstoUniformly (fun η g ↦ ∑ i : ι η, a η i * c l η i * (ρ η i g).trace)
      (fun g ↦ b l * (r g).trace) F) (y : I → α → MonoidAlgebra O G)
    (hy_rel : ∀ θ i,
      ∑ l ∈ S, c l θ i • MonoidAlgebra.lift O (Matrix (n θ i) (n θ i) K) G (ρ θ i) (y θ l) = 0)
    {M : Matrix m m K}
    (hM_eq : ∀ θ, ∑ l ∈ S, b l • MonoidAlgebra.lift O (Matrix m m K) G r (y θ l) = M) :
    M = 0 := by
  obtain ⟨t₀⟩ := F.nonempty_of_neBot
  refine hr_nondeg M ?_ fun g ↦ ?_
  · rw [← hM_eq t₀]
    refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.span_le_restrictScalars O K _
      (by rw [← MonoidAlgebra.toSubmodule_range_lift]; exact ⟨y t₀ l, rfl⟩)
  let err (θ : I) (l : α) : K :=
    b l * (MonoidAlgebra.lift O (Matrix m m K) G r (y θ l * MonoidAlgebra.single g 1)).trace -
      ∑ i : ι θ, a θ i * c l θ i * (MonoidAlgebra.lift O (Matrix (n θ i) (n θ i) K) G (ρ θ i)
        (y θ l * MonoidAlgebra.single g 1)).trace
  have h_lim : Tendsto (fun θ ↦ ∑ l ∈ S, err θ l) F (nhds (∑ _l ∈ S, (0 : K))) :=
    tendsto_finsetSum S fun l hl ↦ nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε ↦
      (eventually_trace_sub_sum_mem_closedBall hO (h_conv l hl) hε).mono fun θ hθ ↦ hθ _
  have h_const (θ : I) : ∑ l ∈ S, err θ l = (M * r g).trace := by
    have h_rel : ∑ i : ι θ, a θ i * ((∑ l ∈ S, c l θ i • MonoidAlgebra.lift O
      (Matrix (n θ i) (n θ i) K) G (ρ θ i) (y θ l)) * ρ θ i g).trace = 0 := by simp [hy_rel]
    have h_exp : ∑ l ∈ S, err θ l = (M * r g).trace - ∑ i : ι θ, a θ i * ((∑ l ∈ S, c l θ i •
        MonoidAlgebra.lift O (Matrix (n θ i) (n θ i) K) G (ρ θ i) (y θ l)) * ρ θ i g).trace := by
      rw [← hM_eq θ]
      simp [err, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Finset.sum_comm (s := S),
        mul_assoc]
    rw [h_exp, h_rel, sub_zero]
  exact (tendsto_const_nhds_iff.mp (h_lim.congr h_const)).trans Finset.sum_const_zero

end UltrametricTraceLimit

end TauCeti.RepresentationTheory

namespace MonoidHom

/-- Expanding `Polynomial.aeval (φ s) P * φ g` by coefficients expresses its trace as a finite sum
of traces of `φ (s ^ l * g)`. -/
theorem trace_aeval_mul_eq_sum_range {K G n : Type*} [CommRing K] [Monoid G] [Fintype n]
    [DecidableEq n] (φ : G →* Matrix n n K) (s g : G) {N : ℕ} {P : K[X]} (hP : P.natDegree < N) :
    (Polynomial.aeval (φ s) P * φ g).trace =
      ∑ l ∈ Finset.range N, P.coeff l * (φ (s ^ l * g)).trace := by
  rw [Polynomial.aeval_eq_sum_range' hP]
  simp [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_smul, map_mul, map_pow]

end MonoidHom

namespace TauCeti.RepresentationTheory

/-- Annihilating polynomials of bounded degree pass to pointwise trace limits over a Hausdorff
topological commutative ring `K` with continuous addition along a nontrivial filter `F`: if `Q θ i`
annihilates `ρ θ i s` for all `θ` and `i`, all degrees are strictly below `N`, and for each `l < N`
and `g : G` the traces weighted by `a η i * (Q η i).coeff l` converge along `F` to
`P.coeff l * (r g).trace`, then `P` annihilates `r s`, provided `r` has nondegenerate trace pairing
on `Submodule.span K (Set.range r)`. -/
theorem aeval_eq_zero_of_trace_limit {K G I m : Type*} [CommRing K] [TopologicalSpace K]
    [ContinuousAdd K] [T2Space K] [Monoid G] [Fintype m] [DecidableEq m]
    {ι : I → Type*} [∀ η, Fintype (ι η)]
    {n : (η : I) → ι η → Type*} [∀ η i, Fintype (n η i)] [∀ η i, DecidableEq (n η i)]
    {F : Filter I} [F.NeBot] {r : G →* Matrix m m K}
    {ρ : (η : I) → (i : ι η) → G →* Matrix (n η i) (n η i) K} {a : (η : I) → ι η → K}
    (hr_nondeg : ∀ M ∈ Submodule.span K (Set.range r), (∀ g : G, (M * r g).trace = 0) → M = 0)
    (s : G) {N : ℕ} {P : K[X]} {Q : (η : I) → ι η → K[X]}
    (hP : P.natDegree < N) (hQ : ∀ θ i, (Q θ i).natDegree < N)
    (h_kill : ∀ θ i, Polynomial.aeval (ρ θ i s) (Q θ i) = 0)
    (h_conv : ∀ l < N, ∀ g : G, Tendsto
      (fun η ↦ ∑ i : ι η, a η i * (Q η i).coeff l * (ρ η i g).trace)
      F (nhds (P.coeff l * (r g).trace))) :
    Polynomial.aeval (r s) P = 0 := by
  refine hr_nondeg _ ?_ fun g ↦ ?_
  · rw [Polynomial.aeval_eq_sum_range' hP]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [← map_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s ^ l, rfl⟩)
  · have h_lim : Tendsto
        (fun η ↦ ∑ l ∈ Finset.range N,
          ∑ i : ι η, a η i * (Q η i).coeff l * (ρ η i (s ^ l * g)).trace)
        F (nhds (∑ l ∈ Finset.range N, P.coeff l * (r (s ^ l * g)).trace)) :=
      tendsto_finsetSum (Finset.range N) fun l hl ↦
        h_conv l (Finset.mem_range.mp hl) (s ^ l * g)
    have h_lhs (η : I) :
        ∑ l ∈ Finset.range N,
          ∑ i : ι η, a η i * (Q η i).coeff l * (ρ η i (s ^ l * g)).trace = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsum : ∑ l ∈ Finset.range N, a η i * (Q η i).coeff l * (ρ η i (s ^ l * g)).trace =
          a η i * (Polynomial.aeval (ρ η i s) (Q η i) * ρ η i g).trace := by
        rw [(ρ η i).trace_aeval_mul_eq_sum_range s g (hQ η i), Finset.mul_sum]
        simp [mul_assoc]
      rw [hsum, h_kill η i, zero_mul, Matrix.trace_zero, mul_zero]
    rw [← r.trace_aeval_mul_eq_sum_range s g hP] at h_lim
    exact (tendsto_const_nhds_iff.mp (h_lim.congr h_lhs)).symm

/-- Over a characteristic-zero Hausdorff topological field `K` with continuous addition, along a
nontrivial filter `F`, annihilating polynomials of bounded degree pass to pointwise trace limits for
any semisimple matrix representation `r`: if `Q θ i` annihilates `ρ θ i s` with `deg (Q θ i) < N`,
`deg P < N`, and for each `l < N` and `g : G` the traces weighted by `a η i * (Q η i).coeff l`
converge along `F` to `P.coeff l * (r g).trace`, then `P` annihilates `r s`. -/
theorem aeval_eq_zero_of_trace_limit_semisimple {K G I m : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [ContinuousAdd K] [T2Space K] [Monoid G] [Fintype m] [DecidableEq m]
    {ι : I → Type*} [∀ η, Fintype (ι η)]
    {n : (η : I) → ι η → Type*} [∀ η i, Fintype (n η i)] [∀ η i, DecidableEq (n η i)]
    {F : Filter I} [F.NeBot] {r : G →* Matrix m m K}
    [Representation.IsSemisimpleRepresentation
      ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r)]
    {ρ : (η : I) → (i : ι η) → G →* Matrix (n η i) (n η i) K} {a : (η : I) → ι η → K}
    (s : G) {N : ℕ} {P : K[X]} {Q : (η : I) → ι η → K[X]}
    (hP : P.natDegree < N) (hQ : ∀ θ i, (Q θ i).natDegree < N)
    (h_kill : ∀ θ i, Polynomial.aeval (ρ θ i s) (Q θ i) = 0)
    (h_conv : ∀ l < N, ∀ g : G, Tendsto
      (fun η ↦ ∑ i : ι η, a η i * (Q η i).coeff l * (ρ η i g).trace)
      F (nhds (P.coeff l * (r g).trace))) :
    Polynomial.aeval (r s) P = 0 :=
  aeval_eq_zero_of_trace_limit
    (fun _ hM htr ↦ r.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hM htr)
    s hP hQ h_kill h_conv

end TauCeti.RepresentationTheory
