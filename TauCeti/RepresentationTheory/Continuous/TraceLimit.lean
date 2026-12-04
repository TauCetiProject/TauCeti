/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.RepresentationTheory.Semisimple.TraceForm
import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.Ultrametric

/-!
# Relations and annihilating polynomials at uniform limits of traces

Let `O` be a commutative ring mapping into the closed unit ball of an ultrametric normed
commutative ring `K`, and let `G` be a monoid. Uniform convergence on `G` of linear combinations of
traces of matrix representations `ρ η i` to a scalar multiple of the trace of `r` extends uniformly
to `MonoidAlgebra O G` (`eventually_trace_sub_sum_mem_closedBall`).

When `r` has nondegenerate trace pairing on `Submodule.span K (Set.range r)` (in particular for any
semisimple representation in characteristic zero via
`TauCeti.RepresentationTheory.Semisimple.TraceForm` and
`Matrix.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`), `K`-linear relations among the images of
elements of `MonoidAlgebra O G` in each `ρ θ i`, with coefficients whose weighted traces converge
uniformly and whose limit combination yields a `θ`-independent matrix `M` in `r`, force `M = 0`
(`matrix_eq_zero_of_trace_limit_relation`). As a consequence, annihilating polynomials of bounded
degree pass to uniform trace limits (`aeval_eq_zero_of_trace_limit`,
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

variable {O K G I m : Type*} [CommRing O] [NormedCommRing K] [IsUltrametricDist K] [Algebra O K]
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
  let reg : Representation O G (MonoidAlgebra O G) :=
    { toFun := fun g ↦ LinearMap.mulLeft O (MonoidAlgebra.single g 1)
      map_one' := by ext; simp
      map_mul' := fun g h ↦ by ext; simp [mul_assoc] }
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
    simp [Representation.asAlgebraHom_apply, reg, MonoidAlgebra.smul_single]
  have hbound := Representation.norm_map_asAlgebraHom_apply_le_of_isUltrametricDist reg y 1 D
    (fun g _ ↦ hO _) (fun g ↦ by
      simpa [D, reg, MonoidAlgebra.lift_single, ← dist_eq_norm] using (hη g).le)
  simpa [D, hact] using hbound

/-- If `∑ l ∈ S, c l θ i • ρ θ i (y θ l) = 0` in every approximating representation, the
`a · c`-weighted traces `∑ i, a θ i * c l θ i * tr (ρ θ i ·)` converge uniformly to `b l • tr r`,
and `∑ l ∈ S, b l • r (y θ l) = M` is independent of `θ`, then `M = 0`, provided `r` has
nondegenerate trace pairing on the `K`-span of its image. -/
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

/-- Annihilating polynomials of bounded degree pass to uniform trace limits: if `Q θ i` annihilates
`ρ θ i s` for all `θ` and `i`, all degrees are strictly below `N`, and the traces weighted by
`a η i * (Q η i).coeff l` converge uniformly to `P.coeff l • tr r`, then `P` annihilates `r s`,
provided `r` has nondegenerate trace pairing on the `K`-span of its image. -/
theorem aeval_eq_zero_of_trace_limit
    (hO : ∀ c : O, ‖algebraMap O K c‖ ≤ 1) [F.NeBot]
    (hr_nondeg : ∀ M ∈ Submodule.span K (Set.range r), (∀ g : G, (M * r g).trace = 0) → M = 0)
    (s : G) {N : ℕ} {P : K[X]} {Q : (η : I) → ι η → K[X]}
    (hP : P.natDegree < N) (hQ : ∀ θ i, (Q θ i).natDegree < N)
    (h_kill : ∀ θ i, Polynomial.aeval (ρ θ i s) (Q θ i) = 0)
    (h_conv : ∀ l < N, TendstoUniformly
      (fun η g ↦ ∑ i : ι η, a η i * (Q η i).coeff l * (ρ η i g).trace)
      (fun g ↦ P.coeff l * (r g).trace) F) :
    Polynomial.aeval (r s) P = 0 := by
  refine matrix_eq_zero_of_trace_limit_relation hO hr_nondeg (Finset.range N)
    (b := fun l ↦ P.coeff l) (c := fun l θ i ↦ (Q θ i).coeff l)
    (fun l hl ↦ h_conv l (Finset.mem_range.mp hl)) (fun _ l ↦ MonoidAlgebra.single (s ^ l) 1) ?_ ?_
  · exact fun θ i ↦ by simpa [MonoidAlgebra.lift_single, map_pow,
      Polynomial.aeval_eq_sum_range' (hQ θ i), Algebra.smul_def] using h_kill θ i
  · exact fun _ ↦ by
      simp [MonoidAlgebra.lift_single, map_pow, Polynomial.aeval_eq_sum_range' hP, Algebra.smul_def]

end UltrametricTraceLimit

/-- Over a field of characteristic zero, the trace pairing on `Submodule.span K (Set.range r)` is
nondegenerate for any semisimple matrix representation `r : G →* Matrix m m K`. -/
theorem _root_.Matrix.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero {K G m : Type*} [Field K]
    [CharZero K] [Monoid G] [Fintype m] [DecidableEq m] (r : G →* Matrix m m K)
    [Representation.IsSemisimpleRepresentation
      ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r)]
    {M : Matrix m m K} (hM : M ∈ Submodule.span K (Set.range r))
    (htr : ∀ g : G, (M * r g).trace = 0) : M = 0 := by
  let e := Matrix.toLinAlgEquiv' (R := K) (n := m)
  refine e.injective (map_zero e ▸ Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero
    (e.toMonoidHom.comp r) ?_ fun g ↦ ?_)
  · simpa [Set.range_comp] using Submodule.apply_mem_span_image_of_mem_span e.toLinearMap hM
  · have he (X : Matrix m m K) : e X = X.mulVecLin := LinearMap.ext (Matrix.toLinAlgEquiv'_apply X)
    have hcomp : (e.toMonoidHom.comp r) g = e (r g) := by simp
    rw [hcomp, ← map_mul, he, Matrix.trace_mulVecLin_eq]
    exact htr g

/-- Over a characteristic-zero ultrametric normed field `K`, annihilating polynomials of bounded
degree pass to uniform trace limits for any semisimple matrix representation `r`. -/
theorem aeval_eq_zero_of_trace_limit_semisimple {O K G I m : Type*} [CommRing O] [NormedField K]
    [CharZero K] [IsUltrametricDist K] [Algebra O K] [Monoid G] [Fintype m] [DecidableEq m]
    {ι : I → Type*} [∀ η, Fintype (ι η)]
    {n : (η : I) → ι η → Type*} [∀ η i, Fintype (n η i)] [∀ η i, DecidableEq (n η i)]
    (hO : ∀ c : O, ‖algebraMap O K c‖ ≤ 1) {F : Filter I} [F.NeBot] {r : G →* Matrix m m K}
    [Representation.IsSemisimpleRepresentation
      ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r)]
    {ρ : (η : I) → (i : ι η) → G →* Matrix (n η i) (n η i) K} {a : (η : I) → ι η → K}
    (s : G) {N : ℕ} {P : K[X]} {Q : (η : I) → ι η → K[X]}
    (hP : P.natDegree < N) (hQ : ∀ θ i, (Q θ i).natDegree < N)
    (h_kill : ∀ θ i, Polynomial.aeval (ρ θ i s) (Q θ i) = 0)
    (h_conv : ∀ l < N, TendstoUniformly
      (fun η g ↦ ∑ i : ι η, a η i * (Q η i).coeff l * (ρ η i g).trace)
      (fun g ↦ P.coeff l * (r g).trace) F) :
    Polynomial.aeval (r s) P = 0 :=
  aeval_eq_zero_of_trace_limit hO
    (fun _ hM htr ↦ Matrix.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero r hM htr)
    s hP hQ h_kill h_conv

end TauCeti.RepresentationTheory
