/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.MvPolynomial.Rename
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.TowerLimit.Topology
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.RingTheory.Derivation.Topology
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# The coordinate algebra of tuples of Laurent series

Fix a commutative ring `k` and an index type `ι`. A tuple `q = (q_i)_(i : ι)` of Laurent series
over a commutative `k`-algebra `R` with poles of order at most `N` has the coordinates
`q_(i,j) = coeff_j(q_i)`, `j ≥ -N`. The ind-affine space of such tuples is the union of the affine
spaces `(t^(-N) R[[t]])^ι`, whose coordinate algebras are the polynomial algebras

`A_N = k[q_(i,j) : i : ι, j ≥ -N]`

(`TauCeti.LaurentCoordinateAlgebra.Stage`). The closed inclusion of the stage `N` into the stage
`M ≥ N` corresponds to the restriction `A_M → A_N` which sends the coordinates with
`-M ≤ j < -N` to zero and keeps the others (`TauCeti.LaurentCoordinateAlgebra.stageRestrict`).
The coordinate algebra of the ind-affine space is the inverse limit

`lim_N A_N`

of these restrictions (`TauCeti.LaurentCoordinateAlgebra`), the algebra of compatible sequences
of polynomials, with the projections `proj N` to the stages. It is the limit of a tower of rings
in the sense of `TauCeti.IsRingTowerLimit`, every projection is surjective, so each stage is the
quotient of the limit by the kernel of its projection, and its topology is the inverse-limit
topology for discrete stages: the kernels of the projections form a basis of neighbourhoods of
zero, and it is a complete Hausdorff topological ring. These topological facts are instances of the
general results for limits of towers of discrete rings in `TauCeti.RingTheory.TowerLimit.Topology`.

Each coordinate `q_(i,j)`, for every integer `j`, is an element of the limit
(`TauCeti.LaurentCoordinateAlgebra.coord`), whose image in the stage `N` is the variable
`q_(i,j)` when `j ≥ -N` and zero otherwise. A compatible sequence may involve infinitely many
coordinates: the sequence whose image in the stage `N` is `∑_(-N ≤ j < 0) q_(i,j)` is compatible,
and it is not a polynomial in finitely many coordinates.

**Evaluation.** A tuple `q` of Laurent series over `R` whose poles are bounded by `N`
(`TauCeti.LaurentCoordinateAlgebra.IsPoleBound`) defines the character
`eval_q : lim_N A_N → R` obtained by projecting to the stage `N` and substituting
`q_(i,j) ↦ coeff_j(q_i)` (`TauCeti.LaurentCoordinateAlgebra.eval`). It is independent of the
admissible `N` (`TauCeti.LaurentCoordinateAlgebra.eval_eq_comp`), takes the value `coeff_j(q_i)` at
every coordinate `q_(i,j)` (`TauCeti.LaurentCoordinateAlgebra.eval_coord`), kills the kernel of the
projection to every admissible stage, and is natural in `R`
(`TauCeti.LaurentCoordinateAlgebra.eval_map`). A finite tuple always has a common pole bound
(`TauCeti.LaurentCoordinateAlgebra.exists_isPoleBound`).

**Continuous characters.** An additive map from the coordinate algebra to a discrete group, for
instance a character with values in a discrete `k`-algebra `R`, is continuous exactly when it kills
the kernel of some projection
(`TauCeti.LaurentCoordinateAlgebra.continuous_iff_exists_proj_eq_zero`). Every continuous character
with values in a discrete `k`-algebra `R` is the evaluation at a tuple with bounded poles
(`TauCeti.LaurentCoordinateAlgebra.exists_eval_eq_of_continuous`). For finite `ι` the map
`q ↦ eval_q` is then a bijection from the `ι`-tuples of Laurent series over `R` onto the continuous
`k`-algebra maps to `R`
(`TauCeti.LaurentCoordinateAlgebra.continuousCharacterEquiv`). This is the sense in which the
topological algebra `lim_N A_N` represents the ind-affine space of Laurent tuples on discrete test
algebras.

**The universal property.** More generally, let `S` be a complete Hausdorff linearly topologized
commutative `k`-algebra. Elements `s i j` of `S` which tend to zero as `j → -∞`, uniformly in `i`,
define a continuous homomorphism `lim_N A_N → S` with `q_(i,j) ↦ s i j`
(`TauCeti.LaurentCoordinateAlgebra.lift`), and only one, since the polynomials in the coordinates
are dense (`TauCeti.LaurentCoordinateAlgebra.algHom_ext_of_continuous`).

**Rescaling.** Multiplying a Laurent tuple by a unit `c` of `k` is an automorphism of the
ind-affine space. On the coordinate algebra it is the automorphism `q_(i,j) ↦ c q_(i,j)` of
topological algebras (`TauCeti.LaurentCoordinateAlgebra.scaleEquiv`), which preserves the kernel of
each projection.

For opers on the punctured disc in Drinfeld–Sokolov coordinates, with `ι` indexing the
coordinates, this is the topological algebra of functions on opers, and evaluation at an oper is
the character of this algebra attached to that oper.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.Stage`: the polynomial algebra `A_N`.
* `TauCeti.LaurentCoordinateAlgebra.stageRestrict`: the restriction `A_M → A_N`.
* `TauCeti.LaurentCoordinateAlgebra`: the inverse limit `lim_N A_N`, with its projections
  `TauCeti.LaurentCoordinateAlgebra.proj`, coordinates `TauCeti.LaurentCoordinateAlgebra.coord`
  and its inverse-limit uniform structure.
* `TauCeti.LaurentCoordinateAlgebra.stageLift`: the polynomial section `A_N → lim_N A_N` of the
  projection.
* `TauCeti.LaurentCoordinateAlgebra.ofMvPolynomial`: the inclusion of the polynomials in all the
  coordinates `q_(i,j)`, `j ∈ ℤ`.
* `TauCeti.LaurentCoordinateAlgebra.quotientKerProjEquiv`: the isomorphism
  `lim_N A_N ⧸ ker(proj N) ≃ A_N`.
* `TauCeti.LaurentCoordinateAlgebra.eval`: evaluation at a tuple of Laurent series with bounded
  poles.
* `TauCeti.LaurentCoordinateAlgebra.continuousCharacterEquiv`: tuples of Laurent series are the
  continuous characters.
* `TauCeti.LaurentCoordinateAlgebra.continuousCharacterEquivOfEquiv`: the same for a topological
  algebra isomorphic to the coordinate algebra.
* `TauCeti.LaurentCoordinateAlgebra.lift`: the continuous homomorphism to a complete linearly
  topologized algebra with prescribed values on the coordinates.
* `TauCeti.LaurentCoordinateAlgebra.genericTuple`: the generic tuple over the stage `A_N`.
* `TauCeti.LaurentCoordinateAlgebra.pullback`: the homomorphism of coordinate algebras attached to a
  map of tuples, given by its values at the generic tuples.
* `TauCeti.LaurentCoordinateAlgebra.extendLinear`: the continuous extension of a linear map from the
  polynomials in the coordinates to a complete Hausdorff module.
* `TauCeti.LaurentCoordinateAlgebra.scaleEquiv`: the automorphism multiplying every coordinate by
  a unit of `k`.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.isRingTowerLimit_proj`: the coordinate algebra is the limit of
  the tower of stages.
* `TauCeti.LaurentCoordinateAlgebra.proj_surjective`: the projections are surjective.
* `TauCeti.LaurentCoordinateAlgebra.ker_stageRestrict`,
  `TauCeti.LaurentCoordinateAlgebra.fg_ker_stageRestrict`: generators of the kernels of the
  restrictions, which are finitely generated for finite `ι`.
* `TauCeti.LaurentCoordinateAlgebra.IsPoleBound.exists_map_eq`: tuples lift along surjections with
  the same pole bound.
* `TauCeti.LaurentCoordinateAlgebra.algebraicIndependent_coord`: the coordinates are algebraically
  independent.
* `TauCeti.LaurentCoordinateAlgebra.hasBasis_nhds_zero`: the kernels of the projections form a
  basis of neighbourhoods of zero.
* `TauCeti.LaurentCoordinateAlgebra.tendsto_nhds_iff`: convergence is eventual constancy in every
  stage.
* `TauCeti.LaurentCoordinateAlgebra.proj_ofMvPolynomial_eq_zero_iff`: a polynomial vanishes in the
  stage `N` exactly when it lies in the ideal generated by the coordinates of pole order above `N`.
* `TauCeti.LaurentCoordinateAlgebra.closure_span_coord_eq_ker_proj`: the kernel of the
  projection to the stage `N` is topologically generated by the coordinates of pole order above `N`.
* `TauCeti.LaurentCoordinateAlgebra.ofMvPolynomial_injective`,
  `TauCeti.LaurentCoordinateAlgebra.denseRange_ofMvPolynomial`: the polynomials form a dense
  subalgebra.
* `TauCeti.LaurentCoordinateAlgebra.eval_eq_comp`, `TauCeti.LaurentCoordinateAlgebra.eval_coord`,
  `TauCeti.LaurentCoordinateAlgebra.eval_map`: evaluation is independent of the admissible stage,
  is the coefficient on coordinates and is natural in the coefficients.
* `TauCeti.LaurentCoordinateAlgebra.eval_apply_eq_eval`: the values of the image of a function under
  a continuous homomorphism are determined by those of the images of the coordinates.
* `TauCeti.LaurentCoordinateAlgebra.eval_scaleEquiv`: the values of a rescaled function.
* `TauCeti.LaurentCoordinateAlgebra.forall_proj_eq_zero_eval_eq_zero_iff`: the kernel of the
  projection to the stage `N` cuts out the tuples with poles bounded by `N`.
* `TauCeti.LaurentCoordinateAlgebra.continuous_iff_exists_proj_eq_zero`: an additive map with
  discrete values, for instance a character, is continuous exactly when it kills the kernel of some
  projection.
* `TauCeti.LaurentCoordinateAlgebra.exists_eval_eq_of_continuous`: continuous characters with
  discrete values are evaluations at tuples with bounded poles, for every index type.
* `TauCeti.LaurentCoordinateAlgebra.tendsto_aeval_proj_lift`: the lift is the limit of the
  polynomial substitutions in the stages.
* `TauCeti.LaurentCoordinateAlgebra.lift_sub_aeval_proj_mem`: modulo a closed ideal containing the
  prescribed values of low index, the lift is a polynomial substitution in a single stage.
* `TauCeti.LaurentCoordinateAlgebra.algHom_ext_of_continuous`: continuous homomorphisms are
  determined by their values on the coordinates, and
  `TauCeti.LaurentCoordinateAlgebra.sub_mem_of_forall_coord_sub_mem` is the version modulo a closed
  ideal.
* `TauCeti.LaurentCoordinateAlgebra.derivation_ext_of_continuous`: continuous derivations are
  determined by their values on the coordinates.
* `TauCeti.LaurentCoordinateAlgebra.linearMap_ext_of_continuous`: continuous linear maps are
  determined by their values on the monomials in the coordinates.
* `TauCeti.LaurentCoordinateAlgebra.ext_of_forall_eval_eq`: over an infinite domain, an element is
  determined by its values.
* `TauCeti.LaurentCoordinateAlgebra.eval_pullback`: the values of a pullback.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §4.3.1, (4.3-1), for the polynomial
  algebra of functions on regular opers in Drinfeld–Sokolov coordinates, and Lemma 4.3.5 for the
  completion of the polynomial algebra in all coefficients in which the ideals generated by the
  coefficients of high pole order form a basis of neighbourhoods of `0`.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, Corollary 1.3.2, for the representation of the functor of opers on the punctured
  disc by the ind-scheme of Laurent series with values in the Kostant slice.
-/

public section

noncomputable section

open MvPolynomial Filter Topology

namespace TauCeti

namespace LaurentCoordinateAlgebra

variable (ι k : Type*) [CommRing k]

/-- The coordinates `q_(i,j)` with `j ≥ -N` of a tuple of Laurent series with poles of order at most
`N`, indexed by `ι`. -/
abbrev StageIndex (N : ℕ) : Type _ :=
  {p : ι × ℤ // -(N : ℤ) ≤ p.2}

/-- The coordinate algebra `A_N = k[q_(i,j) : j ≥ -N]` of the `ι`-tuples of Laurent series with
poles of order at most `N`. -/
abbrev Stage (N : ℕ) : Type _ :=
  MvPolynomial (StageIndex ι N) k

variable {ι k}

variable (ι) in
/-- For `N ≤ M`, the coordinates allowed at the stage `N` are among those allowed at the stage
`M`. -/
def stageInclusion {N M : ℕ} (h : N ≤ M) : StageIndex ι N ↪ StageIndex ι M :=
  Subtype.impEmbedding _ _ fun _ hp ↦ by omega

@[simp]
theorem coe_stageInclusion {N M : ℕ} (h : N ≤ M) (p : StageIndex ι N) :
    (stageInclusion ι h p : ι × ℤ) = p :=
  (rfl)

/-- The restriction `A_M → A_N` of coordinate algebras for `N ≤ M`, dual to the inclusion of the
tuples with poles of order at most `N` among those with poles of order at most `M`: it keeps the
coordinates `q_(i,j)` with `j ≥ -N` and sends the others to zero. It is
`MvPolynomial.killCompl` along `TauCeti.LaurentCoordinateAlgebra.stageInclusion`. -/
def stageRestrict {N M : ℕ} (h : N ≤ M) : Stage ι k M →ₐ[k] Stage ι k N :=
  killCompl (stageInclusion ι h).injective

theorem stageRestrict_X_of_le {N M : ℕ} (h : N ≤ M) (p : StageIndex ι M)
    (hp : -(N : ℤ) ≤ p.val.2) : stageRestrict (k := k) h (X p) = X ⟨p.val, hp⟩ :=
  killCompl_X (stageInclusion ι h).injective ⟨p.val, hp⟩

theorem stageRestrict_X_of_lt {N M : ℕ} (h : N ≤ M) (p : StageIndex ι M)
    (hp : p.val.2 < -(N : ℤ)) : stageRestrict (k := k) h (X p) = 0 :=
  killCompl_X_of_notMem_range _ fun ⟨p', hp'⟩ ↦ by
    have := p'.property
    rw [← hp', coe_stageInclusion] at hp
    omega

@[simp]
theorem stageRestrict_X {N M : ℕ} (h : N ≤ M) (p : StageIndex ι M) :
    stageRestrict (k := k) h (X p) = if hp : -(N : ℤ) ≤ p.val.2 then X ⟨p.val, hp⟩ else 0 := by
  split_ifs with hp
  · exact stageRestrict_X_of_le h p hp
  · exact stageRestrict_X_of_lt h p (not_le.1 hp)

/-- Restricting a stage to itself is the identity. -/
@[simp]
theorem stageRestrict_refl (N : ℕ) :
    stageRestrict (ι := ι) (k := k) (le_refl N) = AlgHom.id k _ :=
  algHom_ext fun p ↦ by simp [stageRestrict_X_of_le _ p p.property]

/-- Restricting from `M` to `L` and then to `N ≤ L` is restricting from `M` to `N`. -/
theorem stageRestrict_comp_stageRestrict {N L M : ℕ} (hNL : N ≤ L) (hLM : L ≤ M) :
    (stageRestrict (ι := ι) (k := k) hNL).comp (stageRestrict hLM) =
      stageRestrict (hNL.trans hLM) := by
  refine algHom_ext fun p ↦ ?_
  by_cases hN : -(N : ℤ) ≤ p.val.2
  · have hL : -(L : ℤ) ≤ p.val.2 := by omega
    rw [AlgHom.comp_apply, stageRestrict_X_of_le _ _ hL, stageRestrict_X_of_le _ _ hN,
      stageRestrict_X_of_le hNL (⟨p.val, hL⟩ : StageIndex ι L) hN]
  · rw [AlgHom.comp_apply, stageRestrict_X_of_lt _ _ (not_le.1 hN)]
    by_cases hL : -(L : ℤ) ≤ p.val.2
    · rw [stageRestrict_X_of_le _ _ hL,
        stageRestrict_X_of_lt hNL (⟨p.val, hL⟩ : StageIndex ι L) (not_le.1 hN)]
    · rw [stageRestrict_X_of_lt _ _ (not_le.1 hL), map_zero]

@[simp]
theorem stageRestrict_stageRestrict {N L M : ℕ} (hNL : N ≤ L) (hLM : L ≤ M) (x : Stage ι k M) :
    stageRestrict hNL (stageRestrict hLM x) = stageRestrict (hNL.trans hLM) x :=
  AlgHom.congr_fun (stageRestrict_comp_stageRestrict hNL hLM) x

/-- For `N ≤ M` the restriction `A_M → A_N` is surjective. -/
theorem stageRestrict_surjective {N M : ℕ} (h : N ≤ M) :
    Function.Surjective (stageRestrict (ι := ι) (k := k) h) :=
  fun x ↦ ⟨rename (stageInclusion ι h) x, killCompl_rename_app _ x⟩

/-- The kernel of the restriction `A_M → A_N` is generated by the coordinates `q_(i,j)` with
`-M ≤ j < -N`. -/
theorem ker_stageRestrict {N M : ℕ} (h : N ≤ M) :
    RingHom.ker (stageRestrict (ι := ι) (k := k) h : Stage ι k M →+* Stage ι k N) =
      Ideal.span (X '' {p : StageIndex ι M | p.val.2 < -(N : ℤ)}) := by
  rw [stageRestrict, ker_killCompl]
  congr 2
  ext p
  have hp : p ∈ Set.range (stageInclusion ι h) ↔ -(N : ℤ) ≤ p.val.2 :=
    ⟨fun ⟨p', hp'⟩ ↦ hp' ▸ p'.property, fun hp ↦ ⟨⟨p.val, hp⟩, Subtype.ext (by simp)⟩⟩
  rw [Set.mem_compl_iff, hp, Set.mem_ofPred_eq, not_le]

/-- For finite `ι` the kernel of the restriction `A_M → A_N` is finitely generated: the tuples with
poles of order at most `N` are cut out by finitely many equations in every stage. -/
theorem fg_ker_stageRestrict [Finite ι] {N M : ℕ} (h : N ≤ M) :
    (RingHom.ker (stageRestrict (ι := ι) (k := k) h : Stage ι k M →+* Stage ι k N)).FG := by
  rw [ker_stageRestrict]
  refine Submodule.fg_span (.image _ (.of_finite_image (f := Subtype.val) ?_
    Subtype.val_injective.injOn))
  refine (Set.finite_univ.prod (Set.finite_Ico (-(M : ℤ)) (-(N : ℤ)))).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨Set.mem_univ _, p.property, hp⟩

variable (ι k) in
/-- The compatible sequences of polynomials `x_N ∈ A_N`, those with `x_N` the restriction of
`x_(N+1)` for every `N`, as a subalgebra of `∀ N, A_N`: the subring
`TauCeti.ringTowerLimit` of the tower of restrictions, which contains the constants. -/
def compatibleSubalgebra : Subalgebra k (∀ N : ℕ, Stage ι k N) :=
  { (ringTowerLimit fun N ↦ (stageRestrict (ι := ι) (k := k) N.le_succ).toRingHom) with
    algebraMap_mem' r := mem_ringTowerLimit.2 fun N ↦ by simp }

theorem mem_compatibleSubalgebra {x : ∀ N : ℕ, Stage ι k N} :
    x ∈ compatibleSubalgebra ι k ↔ ∀ N, stageRestrict N.le_succ (x (N + 1)) = x N :=
  mem_ringTowerLimit

end LaurentCoordinateAlgebra

variable (ι k : Type*) [CommRing k]

/-- The coordinate algebra `lim_N A_N` of the ind-affine space of `ι`-tuples of Laurent series over
`k`: the inverse limit of the polynomial algebras `A_N = k[q_(i,j) : j ≥ -N]` along the
restrictions `A_(N+1) → A_N` killing the coordinates `q_(i,-N-1)`. It carries the inverse-limit
topology of the discrete stages. -/
abbrev LaurentCoordinateAlgebra : Type _ :=
  LaurentCoordinateAlgebra.compatibleSubalgebra ι k

namespace LaurentCoordinateAlgebra

/-- The ring structure of the coordinate algebra, as a subalgebra of the product of the stages. This
shortcut keeps instance search for its quotients and subalgebras from failing when `k` is a
field. -/
instance : CommRing (LaurentCoordinateAlgebra ι k) :=
  Subalgebra.toCommRing _

variable {ι k}

/-! In files with more imports, the search for the action of the coordinate algebra on one of its
ideals goes through the algebra structures of the product of the stages and exceeds the default
limit. The following instances are shortcuts to the standard structures. -/

/-- A shortcut for the multiplication of the elements of an ideal by functions. -/
instance (I : Ideal (LaurentCoordinateAlgebra ι k)) : SMul (LaurentCoordinateAlgebra ι k) I :=
  Submodule.smul I

/-- A shortcut for the module structure of an ideal. -/
instance (I : Ideal (LaurentCoordinateAlgebra ι k)) : Module (LaurentCoordinateAlgebra ι k) I :=
  Submodule.module I

/-- A shortcut for the multiplicative action on an ideal, used by `mul_smul` and `one_smul`. -/
instance (I : Ideal (LaurentCoordinateAlgebra ι k)) : MulAction (LaurentCoordinateAlgebra ι k) I :=
  Module.toDistribMulAction.toMulAction

/-- A shortcut used by `smul_zero` for the elements of an ideal. -/
instance (I : Ideal (LaurentCoordinateAlgebra ι k)) :
    SMulZeroClass (LaurentCoordinateAlgebra ι k) I :=
  DistribSMul.toSMulZeroClass

/-- The projection `lim_N A_N → A_N` to the stage `N`. -/
def proj (N : ℕ) : LaurentCoordinateAlgebra ι k →ₐ[k] Stage ι k N :=
  (Pi.evalAlgHom k (fun N ↦ Stage ι k N) N).comp (compatibleSubalgebra ι k).val

theorem proj_apply (N : ℕ) (x : LaurentCoordinateAlgebra ι k) :
    proj N x = (x : ∀ N, Stage ι k N) N :=
  (rfl)

/-- An element of the coordinate algebra is determined by its projections. -/
@[ext]
theorem ext {x y : LaurentCoordinateAlgebra ι k} (h : ∀ N, proj N x = proj N y) : x = y :=
  Subtype.ext (funext h)

/-- The coordinate algebra is torsion-free as an abelian group if `k` is. -/
instance [HasUniqueDiv k] : HasUniqueDiv (LaurentCoordinateAlgebra ι k) where
  nsmul_right_injective n hn x y h := ext fun N ↦ by
    have : HasUniqueDiv (Stage ι k N) := .of_isTorsionFree ℕ _
    exact nsmul_right_injective hn (by simpa using congrArg (proj N) h)

/-- The projections to adjacent stages are compatible with the restriction between them: this is
the defining property of a compatible sequence. -/
@[simp]
theorem stageRestrict_succ_proj (M : ℕ) (x : LaurentCoordinateAlgebra ι k) :
    stageRestrict M.le_succ (proj (M + 1) x) = proj M x :=
  mem_compatibleSubalgebra.1 x.property M

/-- The projections are compatible with the restrictions between stages. -/
@[simp]
theorem stageRestrict_proj {N M : ℕ} (h : N ≤ M) (x : LaurentCoordinateAlgebra ι k) :
    stageRestrict h (proj M x) = proj N x := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hNM ih => rw [← stageRestrict_stageRestrict hNM M.le_succ, stageRestrict_succ_proj, ih]

variable (ι k) in
/-- The coordinate algebra, with its projections, is the limit of the tower of stages along the
restrictions. -/
theorem isRingTowerLimit_proj :
    IsRingTowerLimit (fun N ↦ (stageRestrict (ι := ι) (k := k) N.le_succ).toRingHom)
      fun N ↦ (proj N).toRingHom where
  comp_eq N := RingHom.ext (stageRestrict_succ_proj N)
  existsUnique x hx := ⟨⟨x, mem_compatibleSubalgebra.2 hx⟩, fun _ ↦ rfl,
    fun _ hy ↦ ext fun N ↦ hy N⟩

/-- An element killed by the projection to the stage `M` is killed by the projection to every stage
`N ≤ M`. -/
theorem proj_eq_zero_of_le {N M : ℕ} (h : N ≤ M) {x : LaurentCoordinateAlgebra ι k}
    (hx : proj M x = 0) : proj N x = 0 :=
  (isRingTowerLimit_proj ι k).π_eq_zero_of_le h hx

/-- The coordinate `q_(i,j)`, for any integer `j`: its image in the stage `N` is the variable
`q_(i,j)` when `j ≥ -N`, and zero otherwise. -/
def coord (i : ι) (j : ℤ) : LaurentCoordinateAlgebra ι k :=
  ⟨fun N ↦ if h : -(N : ℤ) ≤ j then X ⟨(i, j), h⟩ else 0, mem_compatibleSubalgebra.2 fun N ↦ by
    by_cases hN : -(N : ℤ) ≤ j
    · rw [dite_eq_left (by omega : -((N + 1 : ℕ) : ℤ) ≤ j), dite_eq_left hN]
      exact stageRestrict_X_of_le _ (⟨(i, j), _⟩ : StageIndex ι (N + 1)) hN
    · rw [dite_eq_right hN]
      split_ifs
      · exact stageRestrict_X_of_lt _ _ (not_le.1 hN)
      · exact map_zero _⟩

@[simp]
theorem proj_coord {N : ℕ} (i : ι) (j : ℤ) :
    proj N (coord (k := k) i j) = if h : -(N : ℤ) ≤ j then X ⟨(i, j), h⟩ else 0 :=
  (rfl)

theorem proj_coord_of_le {N : ℕ} (i : ι) {j : ℤ} (h : -(N : ℤ) ≤ j) :
    proj N (coord (k := k) i j) = X ⟨(i, j), h⟩ := by
  simp [h]

theorem proj_coord_of_lt {N : ℕ} (i : ι) {j : ℤ} (h : j < -(N : ℤ)) :
    proj N (coord (k := k) i j) = 0 := by
  simp [not_le.2 h]

variable (ι k) in
/-- The polynomial algebra in all the coordinates `q_(i,j)`, `j ∈ ℤ`, mapped to the
coordinate algebra: the homomorphism sending the variable `X_(i,j)` to `q_(i,j)`. -/
def ofMvPolynomial : MvPolynomial (ι × ℤ) k →ₐ[k] LaurentCoordinateAlgebra ι k :=
  aeval fun p ↦ coord p.1 p.2

@[simp]
theorem ofMvPolynomial_X (p : ι × ℤ) : ofMvPolynomial ι k (X p) = coord p.1 p.2 :=
  aeval_X _ _

/-- The image of a polynomial in all the coordinates in the stage `N` is obtained by discarding the
coordinates `q_(i,j)` with `j < -N`. -/
theorem proj_ofMvPolynomial (N : ℕ) (f : MvPolynomial (ι × ℤ) k) :
    proj N (ofMvPolynomial ι k f) =
      killCompl (Subtype.val_injective (p := fun p : ι × ℤ ↦ -(N : ℤ) ≤ p.2)) f := by
  have h : (proj N).comp (ofMvPolynomial ι k) =
      killCompl (Subtype.val_injective (p := fun p : ι × ℤ ↦ -(N : ℤ) ≤ p.2)) := by
    refine algHom_ext fun p ↦ ?_
    by_cases hp : -(N : ℤ) ≤ p.2
    · simpa [hp] using (killCompl_X (R := k) Subtype.val_injective
        (⟨p, hp⟩ : {p : ι × ℤ // -(N : ℤ) ≤ p.2})).symm
    · simp [hp, killCompl_X_of_notMem_range]
  exact AlgHom.congr_fun h f

/-- The polynomial section `A_N → lim_N A_N` of the projection to the stage `N`, sending the
variable `q_(i,j)` to the coordinate `q_(i,j)`: the restriction of `ofMvPolynomial` to the
polynomials in the coordinates with `j ≥ -N`. -/
def stageLift (N : ℕ) : Stage ι k N →ₐ[k] LaurentCoordinateAlgebra ι k :=
  (ofMvPolynomial ι k).comp (rename Subtype.val)

/-- On the polynomials in the coordinates `q_(i,j)` with `j ≥ -N`, the map `ofMvPolynomial` is the
polynomial section of the projection to the stage `N`. -/
theorem ofMvPolynomial_rename_val {N : ℕ} (x : Stage ι k N) :
    ofMvPolynomial ι k (rename Subtype.val x) = stageLift N x :=
  (rfl)

@[simp]
theorem stageLift_X {N : ℕ} (p : StageIndex ι N) :
    stageLift (k := k) N (X p) = coord p.val.1 p.val.2 := by
  rw [← ofMvPolynomial_rename_val, rename_X, ofMvPolynomial_X]

/-- The polynomial section is a section of the projection. -/
@[simp]
theorem proj_stageLift (N : ℕ) (x : Stage ι k N) : proj N (stageLift N x) = x := by
  rw [← ofMvPolynomial_rename_val, proj_ofMvPolynomial, killCompl_rename_app]

/-- For `N ≤ M`, the image in the stage `N` of the polynomial section over the stage `M` is the
restriction. -/
theorem proj_stageLift_of_le {N M : ℕ} (h : N ≤ M) (x : Stage ι k M) :
    proj N (stageLift M x) = stageRestrict h x := by
  rw [← stageRestrict_proj h, proj_stageLift]

/-- The projection `lim_N A_N → A_N` to every stage is surjective, with section `stageLift N`. -/
theorem proj_surjective (N : ℕ) : Function.Surjective (proj (ι := ι) (k := k) N) :=
  fun x ↦ ⟨stageLift N x, proj_stageLift N x⟩

/-- The stage `A_N` is the quotient of the coordinate algebra by the kernel of the projection to
it. -/
def quotientKerProjEquiv (N : ℕ) :
    (LaurentCoordinateAlgebra ι k ⧸
      RingHom.ker (proj (ι := ι) (k := k) N : LaurentCoordinateAlgebra ι k →+* Stage ι k N)) ≃ₐ[k]
        Stage ι k N :=
  Ideal.quotientKerAlgEquivOfSurjective (proj_surjective N)

@[simp]
theorem quotientKerProjEquiv_mk (N : ℕ) (x : LaurentCoordinateAlgebra ι k) :
    quotientKerProjEquiv (ι := ι) (k := k) N (Ideal.Quotient.mk _ x) = proj N x :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (proj_surjective N) x

/-- A polynomial vanishes in the stage `N` exactly when it lies in the ideal generated by the
coordinates `q_(i,j)` with `j < -N`. -/
theorem proj_ofMvPolynomial_eq_zero_iff {N : ℕ} {f : MvPolynomial (ι × ℤ) k} :
    proj N (ofMvPolynomial ι k f) = 0 ↔
      f ∈ Ideal.span (X '' {p : ι × ℤ | p.2 < -(N : ℤ)}) := by
  have hs : (Set.range (Subtype.val : {p : ι × ℤ // -(N : ℤ) ≤ p.2} → ι × ℤ))ᶜ =
      {p : ι × ℤ | p.2 < -(N : ℤ)} := by
    ext; simp
  rw [proj_ofMvPolynomial, ← hs, ← ker_killCompl Subtype.val_injective, RingHom.mem_ker,
    RingHom.coe_coe]

/-- The polynomials in all the coordinates embed in the coordinate algebra. -/
theorem ofMvPolynomial_injective : Function.Injective (ofMvPolynomial ι k) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  -- Choose a stage containing all the variables of `f`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ∈ f.vars, -(N : ℤ) ≤ p.2 := by
    obtain ⟨N, hN⟩ := (f.vars.image fun p ↦ (-p.2).toNat).exists_le
    exact ⟨N, fun p hp ↦ by have := hN _ (Finset.mem_image_of_mem _ hp); omega⟩
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f
    (Subtype.val : {p : ι × ℤ // -(N : ℤ) ≤ p.2} → ι × ℤ) Subtype.val_injective
    fun p hp ↦ ⟨⟨p, hN p hp⟩, rfl⟩
  rw [← proj_stageLift N g, ← ofMvPolynomial_rename_val, hf, map_zero, map_zero]

variable (ι k) in
/-- The coordinates `q_(i,j)`, for `i : ι` and all integers `j`, are algebraically independent. -/
theorem algebraicIndependent_coord :
    AlgebraicIndependent k fun p : ι × ℤ ↦ coord (k := k) p.1 p.2 :=
  ofMvPolynomial_injective

/-- Two algebra maps out of the coordinate algebra which kill the kernel of the same projection
agree as soon as they agree on the coordinates. -/
theorem algHom_ext_of_proj_eq_zero {R : Type*} [CommRing R] [Algebra k R]
    {χ ψ : LaurentCoordinateAlgebra ι k →ₐ[k] R} {N : ℕ}
    (hχ : ∀ x, proj N x = 0 → χ x = 0) (hψ : ∀ x, proj N x = 0 → ψ x = 0)
    (h : ∀ i j, χ (coord i j) = ψ (coord i j)) : χ = ψ := by
  have hlift : χ.comp (stageLift N) = ψ.comp (stageLift N) :=
    algHom_ext fun p ↦ by simpa using h p.val.1 p.val.2
  ext x
  have hx : proj N (x - stageLift N (proj N x)) = 0 := by simp
  have hχx := hχ _ hx
  have hψx := hψ _ hx
  rw [map_sub, sub_eq_zero] at hχx hψx
  rw [hχx, hψx]
  exact AlgHom.congr_fun hlift _

/-! ### Evaluation at tuples of Laurent series -/

section PoleBound

variable {R : Type*} [Zero R]

/-- The natural number `N` bounds the poles of the tuple `q` of Laurent series: every coefficient
of order below `-N` vanishes. -/
def IsPoleBound (q : ι → LaurentSeries R) (N : ℕ) : Prop :=
  ∀ i, ∀ j < -(N : ℤ), (q i).coeff j = 0

theorem isPoleBound_iff {q : ι → LaurentSeries R} {N : ℕ} :
    IsPoleBound q N ↔ ∀ i, ∀ j < -(N : ℤ), (q i).coeff j = 0 :=
  Iff.rfl

theorem IsPoleBound.mono {q : ι → LaurentSeries R} {N M : ℕ} (hN : IsPoleBound q N)
    (h : N ≤ M) : IsPoleBound q M :=
  isPoleBound_iff.2 fun i j hj ↦ isPoleBound_iff.1 hN i j (by omega)

/-- A finite tuple of Laurent series has a common pole bound. -/
theorem exists_isPoleBound [Finite ι] (q : ι → LaurentSeries R) : ∃ N, IsPoleBound q N := by
  obtain ⟨N, hN⟩ := Finite.exists_le fun i ↦ (-(q i).order).toNat
  exact ⟨N, isPoleBound_iff.2 fun i j hj ↦
    HahnSeries.coeff_eq_zero_of_lt_order (by have := hN i; omega)⟩

/-- The tuple with the monomial `r X ^ m` in the component `i` and zero elsewhere has its poles
bounded by every `N` with `-N ≤ m`. -/
theorem isPoleBound_single [DecidableEq ι] (i : ι) {m : ℤ} (r : R) {N : ℕ} (h : -(N : ℤ) ≤ m) :
    IsPoleBound (Pi.single i (HahnSeries.single m r)) N :=
  isPoleBound_iff.2 fun i' j hj ↦ by
    obtain rfl | hi := eq_or_ne i' i
    · rw [Pi.single_eq_same, HahnSeries.coeff_single_of_ne (by omega)]
    · rw [Pi.single_eq_of_ne hi, HahnSeries.coeff_zero]

/-- The sum of two tuples of Laurent series satisfies a common pole bound. -/
theorem IsPoleBound.add {R : Type*} [AddMonoid R] {q q' : ι → LaurentSeries R} {N : ℕ}
    (hq : IsPoleBound q N) (hq' : IsPoleBound q' N) : IsPoleBound (q + q') N :=
  isPoleBound_iff.2 fun i j hj ↦ by
    rw [Pi.add_apply, HahnSeries.coeff_add, isPoleBound_iff.1 hq i j hj,
      isPoleBound_iff.1 hq' i j hj, add_zero]

/-- Applying a zero-preserving map to the coefficients preserves pole bounds. -/
theorem IsPoleBound.map {S F : Type*} [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    {q : ι → LaurentSeries R} {N : ℕ} (hN : IsPoleBound q N) (f : F) :
    IsPoleBound (fun i ↦ (q i).map f) N :=
  isPoleBound_iff.2 fun i j hj ↦ by simp [isPoleBound_iff.1 hN i j hj]

/-- **Tuples of Laurent series lift along surjections with the same pole bound.** Applied to the
surjections of `k`-algebras with nilpotent kernel, this is the formal smoothness of the ind-affine
space of Laurent tuples and of each of its stages. -/
theorem IsPoleBound.exists_map_eq {S F : Type*} [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    {f : F} (hf : Function.Surjective f) {q : ι → LaurentSeries S} {N : ℕ} (hN : IsPoleBound q N) :
    ∃ p : ι → LaurentSeries R, IsPoleBound p N ∧ ∀ i, (p i).map f = q i := by
  choose p hp hsupp using fun i ↦
    HahnSeries.exists_map_eq_and_support_eq (x := q i) fun j ↦ hf ((q i).coeff j)
  refine ⟨p, isPoleBound_iff.2 fun i j hj ↦ ?_, hp⟩
  rw [← not_ne_iff, ← HahnSeries.mem_support, hsupp, HahnSeries.mem_support, not_ne_iff]
  exact isPoleBound_iff.1 hN i j hj

end PoleBound

section Eval

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The evaluation `A_N → R` at a tuple `q` of Laurent series, substituting `coeff_j(q_i)` for the
variable `q_(i,j)`. -/
def stageEval (q : ι → LaurentSeries R) (N : ℕ) : Stage ι k N →ₐ[k] R :=
  aeval fun p ↦ (q p.val.1).coeff p.val.2

@[simp]
theorem stageEval_X (q : ι → LaurentSeries R) {N : ℕ} (p : StageIndex ι N) :
    stageEval (k := k) q N (X p) = (q p.val.1).coeff p.val.2 :=
  aeval_X _ _

/-- If `N` bounds the poles of `q`, evaluating at `q` on the stage `M` factors through the
restriction to the stage `N`. -/
theorem stageEval_comp_stageRestrict {q : ι → LaurentSeries R} {N M : ℕ} (hN : IsPoleBound q N)
    (h : N ≤ M) : (stageEval (k := k) q N).comp (stageRestrict h) = stageEval q M := by
  refine algHom_ext fun p ↦ ?_
  by_cases hp : -(N : ℤ) ≤ p.val.2
  · simp [stageRestrict_X_of_le _ _ hp]
  · simp [stageRestrict_X_of_lt _ _ (not_le.1 hp),
      isPoleBound_iff.1 hN p.val.1 p.val.2 (not_le.1 hp)]

/-- If `N` and `M` both bound the poles of `q`, evaluating at `q` after the projection to the stage
`N` or to the stage `M` gives the same character. -/
theorem stageEval_comp_proj_eq {q : ι → LaurentSeries R} {N M : ℕ} (hN : IsPoleBound q N)
    (hM : IsPoleBound q M) :
    (stageEval (k := k) q N).comp (proj N) = (stageEval q M).comp (proj M) := by
  wlog h : N ≤ M generalizing N M
  · exact (this hM hN (by omega)).symm
  ext x
  simp [← stageEval_comp_stageRestrict hN h]

/-- The evaluation `eval_q : lim_N A_N → R` at a tuple `q` of Laurent series with bounded poles:
the projection to any stage `N` bounding the poles, followed by the substitution
`q_(i,j) ↦ coeff_j(q_i)`. -/
def eval (q : ι → LaurentSeries R) (hq : ∃ N, IsPoleBound q N) :
    LaurentCoordinateAlgebra ι k →ₐ[k] R :=
  (stageEval q hq.choose).comp (proj hq.choose)

/-- Evaluation at `q` may be computed in any stage bounding the poles of `q`. -/
theorem eval_eq_comp {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) {N : ℕ}
    (hN : IsPoleBound q N) : eval (k := k) q hq = (stageEval q N).comp (proj N) :=
  stageEval_comp_proj_eq hq.choose_spec hN

/-- Evaluation at `q` sends the coordinate `q_(i,j)` to the coefficient `coeff_j(q_i)`, for every
integer `j`. -/
@[simp]
theorem eval_coord {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) (i : ι) (j : ℤ) :
    eval (k := k) q hq (coord i j) = (q i).coeff j := by
  obtain ⟨N, hN⟩ := hq
  rw [eval_eq_comp _ hN, AlgHom.comp_apply]
  by_cases h : -(N : ℤ) ≤ j
  · simp [proj_coord_of_le i h]
  · simp [proj_coord_of_lt i (not_le.1 h), isPoleBound_iff.1 hN i j (not_le.1 h)]

/-- Evaluation at `q` kills the kernel of the projection to every stage bounding the poles of
`q`. -/
theorem eval_eq_zero_of_proj_eq_zero {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) {N : ℕ}
    (hN : IsPoleBound q N) {x : LaurentCoordinateAlgebra ι k} (hx : proj N x = 0) :
    eval (k := k) q hq x = 0 := by
  rw [eval_eq_comp hq hN, AlgHom.comp_apply, hx, map_zero]

/-- The number `N` bounds the poles of `q` exactly when evaluation at `q` factors through the
projection to the stage `N`, that is, when it kills the kernel of this projection. -/
theorem isPoleBound_iff_eval_eq_zero {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) {N : ℕ} :
    IsPoleBound q N ↔
      ∀ x : LaurentCoordinateAlgebra ι k, proj N x = 0 → eval (k := k) q hq x = 0 :=
  ⟨fun hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN, fun h ↦ isPoleBound_iff.2 fun i j hj ↦ by
    rw [← eval_coord (k := k) hq, h _ (proj_coord_of_lt i hj)]⟩

variable (k) in
/-- The kernel of the projection to the stage `N` cuts out the tuples with poles bounded by `N`:
all its elements vanish at `q` exactly when `N` bounds the poles of `q`. -/
theorem forall_proj_eq_zero_eval_eq_zero_iff {q : ι → LaurentSeries R}
    (hq : ∃ N, IsPoleBound q N) {N : ℕ} :
    (∀ x : LaurentCoordinateAlgebra ι k, proj N x = 0 → eval q hq x = 0) ↔ IsPoleBound q N :=
  ⟨fun h ↦ isPoleBound_iff.2 fun i j hj ↦ by simpa using h _ (proj_coord_of_lt i hj),
    fun hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN⟩

/-- Evaluation is natural in the coefficient algebra: evaluating at the image of `q` under a
coefficientwise algebra map `f` is evaluating at `q` and then applying `f`. -/
theorem eval_map {S : Type*} [CommRing S] [Algebra k S] {q : ι → LaurentSeries R}
    (hq : ∃ N, IsPoleBound q N) (f : R →ₐ[k] S) :
    eval (k := k) (fun i ↦ (q i).map f) (hq.imp fun _ hN ↦ hN.map f) = f.comp (eval q hq) := by
  obtain ⟨N, hN⟩ := hq
  refine algHom_ext_of_proj_eq_zero (N := N) (fun _ ↦ eval_eq_zero_of_proj_eq_zero _ (hN.map f))
    (fun x hx ↦ ?_) fun i j ↦ by simp
  rw [AlgHom.comp_apply, eval_eq_zero_of_proj_eq_zero _ hN hx, map_zero]

end Eval

/-! ### The generic tuple -/

section GenericTuple

variable (ι k) in
/-- **The generic tuple** of Laurent series with poles of order at most `N`: the tuple over the
stage `A_N` whose `i`-th member has the variables `q_(i,j)`, `j ≥ -N`, as coefficients. Every tuple
with poles bounded by `N` is its image under the evaluation homomorphism from `A_N`
(`TauCeti.LaurentCoordinateAlgebra.map_stageEval_genericTuple`). -/
def genericTuple (N : ℕ) (i : ι) : LaurentSeries (Stage ι k N) :=
  HahnSeries.ofSuppBddBelow (fun j ↦ proj N (coord i j)) <|
    bddBelow_def.2 ⟨-(N : ℤ), fun _ hj ↦ not_lt.1 fun h ↦ hj (proj_coord_of_lt i h)⟩

@[simp]
theorem coeff_genericTuple (N : ℕ) (i : ι) (j : ℤ) :
    (genericTuple ι k N i).coeff j = proj N (coord i j) := by
  rw [genericTuple, HahnSeries.coeff_ofSuppBddBelow]

variable (ι k) in
/-- The poles of the generic tuple over the stage `N` are bounded by `N`. -/
theorem isPoleBound_genericTuple (N : ℕ) : IsPoleBound (genericTuple ι k N) N :=
  isPoleBound_iff.2 fun i j hj ↦ by rw [coeff_genericTuple, proj_coord_of_lt i hj]

/-- The generic tuples over the stages are compatible with the restrictions. -/
@[simp]
theorem map_stageRestrict_genericTuple {N M : ℕ} (h : N ≤ M) (i : ι) :
    (genericTuple ι k M i).map (stageRestrict (k := k) h) = genericTuple ι k N i := by
  ext j : 2
  rw [HahnSeries.map_coeff, coeff_genericTuple, coeff_genericTuple, stageRestrict_proj]

/-- Evaluation at a tuple with poles bounded by `N` carries the generic tuple to it. -/
theorem map_stageEval_genericTuple {R : Type*} [CommRing R] [Algebra k R]
    {q : ι → LaurentSeries R} {N : ℕ} (hN : IsPoleBound q N) (i : ι) :
    (genericTuple ι k N i).map (stageEval (k := k) q N) = q i := by
  ext j
  rw [HahnSeries.map_coeff, coeff_genericTuple, ← eval_coord (k := k) ⟨N, hN⟩,
    eval_eq_comp _ hN, AlgHom.comp_apply]

variable (ι k) in
/-- **Evaluation at the generic tuple** over the stage `N` is the projection to this stage. -/
@[simp]
theorem eval_genericTuple (N : ℕ) :
    eval (k := k) (genericTuple ι k N) ⟨N, isPoleBound_genericTuple ι k N⟩ = proj N := by
  have h : stageEval (k := k) (genericTuple ι k N) N = AlgHom.id k (Stage ι k N) :=
    algHom_ext fun p ↦ by
      rw [stageEval_X, coeff_genericTuple, proj_coord_of_le _ p.property, AlgHom.id_apply]
  rw [eval_eq_comp _ (isPoleBound_genericTuple ι k N), h, AlgHom.id_comp]

end GenericTuple

/-! ### The inverse-limit topology -/

section Topology

/-- The discrete uniform structure on a stage, used to give the coordinate algebra the inverse-limit
uniform structure. -/
local instance stageUniformSpace (N : ℕ) : UniformSpace (Stage ι k N) := ⊥

/-- The inverse-limit uniform structure on the coordinate algebra, induced from the product of the
discrete stages. -/
instance : UniformSpace (LaurentCoordinateAlgebra ι k) :=
  instUniformSpaceSubtype

instance : IsTopologicalRing (LaurentCoordinateAlgebra ι k) :=
  inferInstanceAs (IsTopologicalRing (compatibleSubalgebra ι k).toSubring)

instance : IsUniformAddGroup (LaurentCoordinateAlgebra ι k) :=
  inferInstanceAs (IsUniformAddGroup (compatibleSubalgebra ι k).toSubring.toAddSubgroup)

instance : T2Space (LaurentCoordinateAlgebra ι k) :=
  inferInstanceAs (T2Space (compatibleSubalgebra ι k))

/-- The coordinate algebra carries the uniform structure induced by its projections to the
discrete stages. -/
private theorem isUniformInducing_proj :
    IsUniformInducing fun (x : LaurentCoordinateAlgebra ι k) N ↦ proj N x := by
  have : (fun (x : LaurentCoordinateAlgebra ι k) N ↦ proj N x) = Subtype.val :=
    funext fun x ↦ funext fun N ↦ proj_apply N x
  rw [this]
  exact isUniformInducing_val _

instance : CompleteSpace (LaurentCoordinateAlgebra ι k) :=
  (isRingTowerLimit_proj ι k).completeSpace isUniformInducing_proj

/-- The kernels of the projections form a basis of neighbourhoods of zero in the coordinate
algebra. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : LaurentCoordinateAlgebra ι k)).HasBasis (fun _ ↦ True)
      fun N ↦ {x | proj N x = 0} :=
  (isRingTowerLimit_proj ι k).hasBasis_nhds_zero isUniformInducing_proj.isInducing

/-- **Convergence in the coordinate algebra** is eventual constancy in every stage. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → LaurentCoordinateAlgebra ι k}
    {x : LaurentCoordinateAlgebra ι k} :
    Tendsto f l (𝓝 x) ↔ ∀ N, ∀ᶠ a in l, proj N (f a) = proj N x := by
  simp [(hasBasis_nhds_zero.nhds_of_zero x).tendsto_right_iff, sub_eq_zero]

/-- A multiple `f * g` is small as soon as `f` is small, uniformly in `g`. -/
theorem exists_nat_forall_mul_mem_of_mem_nhds_zero {U : Set (LaurentCoordinateAlgebra ι k)}
    (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f : LaurentCoordinateAlgebra ι k, proj N f = 0 → ∀ g, f * g ∈ U := by
  obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero.mem_iff.1 hU
  exact ⟨N, fun f hf g ↦ hN (by simp [hf])⟩

/-- The coordinates `q_(i,j)` tend to zero as `j → -∞`, uniformly in `i`. -/
theorem tendsto_coord :
    Tendsto (fun p : ι × ℤ ↦ coord (k := k) p.1 p.2) (comap Prod.snd atBot) (𝓝 0) :=
  ((atBot_basis_Iio_neg_natCast.comap _).tendsto_iff hasBasis_nhds_zero).2 fun N _ ↦
    ⟨N, trivial, fun p hp ↦ proj_coord_of_lt p.1 (by simpa using hp)⟩

/-- The polynomials in all the coordinates are dense in the coordinate algebra. -/
theorem denseRange_ofMvPolynomial : DenseRange (ofMvPolynomial ι k) := fun x ↦ by
  refine (mem_closure_iff_nhds_basis (hasBasis_nhds_zero.nhds_of_zero x)).2 fun N _ ↦
    ⟨stageLift N (proj N x), ⟨_, ofMvPolynomial_rename_val _⟩, ?_⟩
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_sub, proj_stageLift, sub_self]

/-- The coordinates generate the coordinate algebra topologically. -/
theorem dense_adjoin_range_coord :
    Dense (Algebra.adjoin k (Set.range fun p : ι × ℤ ↦ coord (k := k) p.1 p.2) :
      Set (LaurentCoordinateAlgebra ι k)) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact denseRange_ofMvPolynomial

/-- The topology of the coordinate algebra is linear: the kernels of the projections are ideals. -/
instance : IsLinearTopology (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra ι k) :=
  .mk_of_hasBasis (S := Ideal (LaurentCoordinateAlgebra ι k)) _
    (s := fun N ↦ RingHom.ker (proj (ι := ι) (k := k) N).toRingHom) <|
    hasBasis_nhds_zero.congr (fun _ ↦ Iff.rfl) fun N _ ↦ by ext x; simp [RingHom.mem_ker]

/-- An additive map from the coordinate algebra to a discrete group, for instance a character with
values in a discrete algebra, is continuous exactly when it kills the kernel of the projection to
some stage. -/
theorem continuous_iff_exists_proj_eq_zero {G F : Type*} [AddGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [FunLike F (LaurentCoordinateAlgebra ι k) G]
    [AddMonoidHomClass F (LaurentCoordinateAlgebra ι k) G] (χ : F) :
    Continuous χ ↔ ∃ N, ∀ x, proj N x = 0 → χ x = 0 :=
  (isRingTowerLimit_proj ι k).continuous_iff_exists_π_eq_zero isUniformInducing_proj.isInducing χ

end Topology

/-! ### The universal property -/

section Lift

variable {S : Type*} [CommRing S] [Algebra k S]

/-- The substitution `q_(i,j) ↦ s i j` in the polynomial stage `N`, precomposed with the projection
to that stage. -/
private def partialLift (s : ι → ℤ → S) (N : ℕ) : LaurentCoordinateAlgebra ι k →ₐ[k] S :=
  (aeval fun p : StageIndex ι N ↦ s p.val.1 p.val.2).comp (proj N)

private theorem partialLift_apply (s : ι → ℤ → S) (N : ℕ) (x : LaurentCoordinateAlgebra ι k) :
    partialLift s N x = aeval (fun p : StageIndex ι N ↦ s p.val.1 p.val.2) (proj N x) :=
  rfl

/-- Modulo an ideal containing all `s i j` with `j < -N`, the substitutions in the later stages
agree with the one in the stage `N`. -/
private theorem partialLift_sub_partialLift_mem {s : ι → ℤ → S} {U : Ideal S} {N M : ℕ}
    (hU : ∀ i, ∀ j < -(N : ℤ), s i j ∈ U) (h : N ≤ M) (x : LaurentCoordinateAlgebra ι k) :
    partialLift s M x - partialLift s N x ∈ U := by
  have key : (Ideal.Quotient.mkₐ k U).comp (aeval fun p : StageIndex ι M ↦ s p.val.1 p.val.2) =
      ((Ideal.Quotient.mkₐ k U).comp (aeval fun p : StageIndex ι N ↦ s p.val.1 p.val.2)).comp
        (stageRestrict h) := by
    refine algHom_ext fun p ↦ ?_
    by_cases hp : -(N : ℤ) ≤ p.val.2
    · simp [stageRestrict_X_of_le _ _ hp]
    · simpa [stageRestrict_X_of_lt _ _ (not_le.1 hp), Ideal.Quotient.eq_zero_iff_mem] using
        hU p.val.1 p.val.2 (not_le.1 hp)
  rw [← Ideal.Quotient.eq]
  simpa [partialLift_apply] using AlgHom.congr_fun key (proj M x)

variable [UniformSpace S] [IsUniformAddGroup S] [IsLinearTopology S S] [CompleteSpace S]

private theorem exists_tendsto_partialLift {s : ι → ℤ → S}
    (hs : ∀ U ∈ 𝓝 (0 : S), ∃ N : ℕ, ∀ i, ∀ j < -(N : ℤ), s i j ∈ U)
    (x : LaurentCoordinateAlgebra ι k) :
    ∃ y, Tendsto (fun N ↦ partialLift s N x) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete ?_
  have hb := (IsLinearTopology.hasBasis_ideal (R := S)).uniformity_of_nhds_zero
  refine hb.cauchySeq_iff'.2 fun U hU ↦ ?_
  obtain ⟨N, hN⟩ := hs U hU
  exact ⟨N, fun M hM ↦ by simpa using neg_mem (partialLift_sub_partialLift_mem hN hM x)⟩

variable [IsTopologicalRing S] [T2Space S]

/-- **The universal property of the coordinate algebra.** Let `S` be a complete Hausdorff linearly
topologized commutative `k`-algebra, and let `s i j`, for `i : ι` and `j : ℤ`, be elements of `S`
which tend to zero as `j → -∞`, uniformly in `i`. Then the substitution `q_(i,j) ↦ s i j`
extends to a `k`-algebra homomorphism `lim_N A_N → S`, the limit of the substitutions in the
stages. It is continuous (`TauCeti.LaurentCoordinateAlgebra.continuous_lift`), and it is the only
continuous homomorphism with these values on the coordinates
(`TauCeti.LaurentCoordinateAlgebra.algHom_ext_of_continuous`). -/
def lift (s : ι → ℤ → S) (hs : ∀ U ∈ 𝓝 (0 : S), ∃ N : ℕ, ∀ i, ∀ j < -(N : ℤ), s i j ∈ U) :
    LaurentCoordinateAlgebra ι k →ₐ[k] S where
  toFun x := (exists_tendsto_partialLift hs x).choose
  map_one' := tendsto_nhds_unique (exists_tendsto_partialLift hs 1).choose_spec (by simp)
  map_mul' x y := tendsto_nhds_unique (exists_tendsto_partialLift hs _).choose_spec <| by
    simpa using (exists_tendsto_partialLift hs x).choose_spec.mul
      (exists_tendsto_partialLift hs y).choose_spec
  map_zero' := tendsto_nhds_unique (exists_tendsto_partialLift hs 0).choose_spec (by simp)
  map_add' x y := tendsto_nhds_unique (exists_tendsto_partialLift hs _).choose_spec <| by
    simpa using (exists_tendsto_partialLift hs x).choose_spec.add
      (exists_tendsto_partialLift hs y).choose_spec
  commutes' r := tendsto_nhds_unique (exists_tendsto_partialLift hs _).choose_spec (by simp)

variable {s : ι → ℤ → S} (hs : ∀ U ∈ 𝓝 (0 : S), ∃ N : ℕ, ∀ i, ∀ j < -(N : ℤ), s i j ∈ U)

/-- The lift is the limit of the substitutions `q_(i,j) ↦ s i j` in the stages. -/
theorem tendsto_aeval_proj_lift (x : LaurentCoordinateAlgebra ι k) :
    Tendsto (fun N ↦ aeval (fun p : StageIndex ι N ↦ s p.val.1 p.val.2) (proj N x)) atTop
      (𝓝 (lift s hs x)) := by
  -- the value of the lift is by definition the chosen limit
  simp only [← partialLift_apply]
  exact (exists_tendsto_partialLift hs x).choose_spec

/-- Modulo a closed ideal containing all `s i j` with `j < -N`, the lift is the substitution
`q_(i,j) ↦ s i j` in the stage `N`. -/
theorem lift_sub_aeval_proj_mem {U : Ideal S} (hUc : IsClosed (U : Set S)) {N : ℕ}
    (hU : ∀ i, ∀ j < -(N : ℤ), s i j ∈ U) (x : LaurentCoordinateAlgebra ι k) :
    lift s hs x - aeval (fun p : StageIndex ι N ↦ s p.val.1 p.val.2) (proj N x) ∈ U := by
  refine hUc.mem_of_tendsto ((tendsto_aeval_proj_lift hs x).sub_const _)
    (eventually_atTop.2 ⟨N, fun _ hM ↦ ?_⟩)
  simpa only [SetLike.mem_coe, partialLift_apply] using partialLift_sub_partialLift_mem hU hM x

/-- The lift sends the coordinate `q_(i,j)` to `s i j`. -/
@[simp]
theorem lift_coord (i : ι) (j : ℤ) : lift (k := k) s hs (coord i j) = s i j := by
  refine tendsto_nhds_unique (tendsto_aeval_proj_lift hs _)
    (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨(-j).toNat, fun N hN ↦ ?_⟩))
  simp [proj_coord_of_le i (show -(N : ℤ) ≤ j by omega)]

/-- The lift is continuous. -/
theorem continuous_lift : Continuous (lift (k := k) s hs) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero,
    hasBasis_nhds_zero.tendsto_iff (IsLinearTopology.hasBasis_open_ideal (R := S))]
  intro U hU
  obtain ⟨N, hN⟩ := hs U (hU.mem_nhds U.zero_mem)
  refine ⟨N, trivial, fun x hx ↦ ?_⟩
  simpa [show proj N x = 0 from hx] using
    lift_sub_aeval_proj_mem hs (U.toAddSubgroup.isClosed_of_isOpen hU) hN x

end Lift

/-- Every element of the coordinate algebra is the limit of the polynomials in the coordinates given
by its projections to the stages. -/
theorem tendsto_stageLift_proj (x : LaurentCoordinateAlgebra ι k) :
    Tendsto (fun N ↦ stageLift N (proj N x)) atTop (𝓝 x) :=
  tendsto_nhds_iff.2 fun N ↦ eventually_atTop.2 ⟨N, fun M hM ↦ by
    rw [proj_stageLift_of_le hM, stageRestrict_proj]⟩

/-- The kernel of the projection to the stage `N`, the ideal of the functions vanishing on the
tuples with poles of order at most `N`, is topologically generated by the coordinates `q_(i,j)`
with `j < -N`. -/
theorem closure_span_coord_eq_ker_proj (N : ℕ) :
    (Ideal.span ((fun p : ι × ℤ ↦ coord (k := k) p.1 p.2) '' {p | p.2 < -(N : ℤ)})).closure =
      RingHom.ker (proj (ι := ι) (k := k) N : LaurentCoordinateAlgebra ι k →+* Stage ι k N) := by
  have hspan {x : LaurentCoordinateAlgebra ι k} (hx : x ∈ Ideal.span
      ((fun p : ι × ℤ ↦ coord (k := k) p.1 p.2) '' {p | p.2 < -(N : ℤ)})) : proj N x = 0 := by
    refine (Ideal.span_le (I := RingHom.ker
      (proj (ι := ι) (k := k) N : LaurentCoordinateAlgebra ι k →+* Stage ι k N))).2 ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact proj_coord_of_lt p.1 hp
  ext x
  rw [← SetLike.mem_coe, Ideal.coe_closure, RingHom.mem_ker, RingHom.coe_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_closure_of_tendsto (tendsto_stageLift_proj x)
    (eventually_atTop.2 ⟨N, fun M hM ↦ ?_⟩)⟩
  · obtain ⟨y, hy, hyx⟩ :=
      (mem_closure_iff_nhds_basis (hasBasis_nhds_zero.nhds_of_zero x)).1 hx N trivial
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_sub, hspan hy, zero_sub, neg_eq_zero] at hyx
    exact hyx
  · have h : proj N (ofMvPolynomial ι k (rename Subtype.val (proj M x))) = 0 := by
      rw [ofMvPolynomial_rename_val, proj_stageLift_of_le hM, stageRestrict_proj, hx]
    have h' := Ideal.mem_map_of_mem (ofMvPolynomial ι k).toRingHom
      (proj_ofMvPolynomial_eq_zero_iff.1 h)
    simpa [Ideal.map_span, Set.image_image, ofMvPolynomial_rename_val] using h'

/-- Two continuous algebra homomorphisms from the coordinate algebra to a Hausdorff algebra agree as
soon as they agree on the coordinates. -/
theorem algHom_ext_of_continuous {S : Type*} [Semiring S] [Algebra k S] [TopologicalSpace S]
    [T2Space S] {φ ψ : LaurentCoordinateAlgebra ι k →ₐ[k] S} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h : ∀ i j, φ (coord i j) = ψ (coord i j)) : φ = ψ := by
  have hstage (N : ℕ) : φ.comp (stageLift N) = ψ.comp (stageLift N) :=
    algHom_ext fun p ↦ by simpa using h p.val.1 p.val.2
  ext x
  refine tendsto_nhds_unique ((hφ.tendsto x).comp (tendsto_stageLift_proj x))
    (((hψ.tendsto x).comp (tendsto_stageLift_proj x)).congr fun N ↦ ?_)
  exact (AlgHom.congr_fun (hstage N) _).symm

/-- Two continuous algebra homomorphisms from the coordinate algebra which agree on the coordinates
modulo a closed ideal agree modulo this ideal. -/
theorem sub_mem_of_forall_coord_sub_mem {S : Type*} [CommRing S] [Algebra k S] [TopologicalSpace S]
    [ContinuousSub S] {I : Ideal S} (hI : IsClosed (I : Set S))
    {φ ψ : LaurentCoordinateAlgebra ι k →ₐ[k] S} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ i j, φ (coord i j) - ψ (coord i j) ∈ I) (x : LaurentCoordinateAlgebra ι k) :
    φ x - ψ x ∈ I := by
  have hstage (N : ℕ) : ((Ideal.Quotient.mkₐ k I).comp φ).comp (stageLift N) =
      ((Ideal.Quotient.mkₐ k I).comp ψ).comp (stageLift N) :=
    algHom_ext fun p ↦ by simpa [Ideal.Quotient.eq] using h p.val.1 p.val.2
  refine hI.mem_of_tendsto (((hφ.sub hψ).tendsto x).comp (tendsto_stageLift_proj x))
    (.of_forall fun N ↦ ?_)
  simpa [Ideal.Quotient.eq] using AlgHom.congr_fun (hstage N) (proj N x)

/-- Two continuous derivations of the coordinate algebra with values in a Hausdorff module agree as
soon as they agree on the coordinates. -/
theorem derivation_ext_of_continuous {M : Type*} [AddCommMonoid M] [Module k M]
    [Module (LaurentCoordinateAlgebra ι k) M] [TopologicalSpace M] [T2Space M]
    {D₁ D₂ : Derivation k (LaurentCoordinateAlgebra ι k) M} (h₁ : Continuous D₁)
    (h₂ : Continuous D₂) (h : ∀ i j, D₁ (coord i j) = D₂ (coord i j)) : D₁ = D₂ :=
  Derivation.ext_of_dense_adjoin dense_adjoin_range_coord h₁ h₂ <|
    Set.forall_mem_range.2 fun p ↦ h p.1 p.2

/-! ### Rescaling the coordinates -/

private theorem exists_smul_coord_mem (c : k) (U : Set (LaurentCoordinateAlgebra ι k))
    (hU : U ∈ 𝓝 0) : ∃ N : ℕ, ∀ i, ∀ j < -(N : ℤ), c • coord i j ∈ U := by
  obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero.mem_iff.1 hU
  exact ⟨N, fun i j hj ↦ hN (by simp [proj_coord_of_lt i hj])⟩

/-- The endomorphism of the coordinate algebra multiplying every coordinate by `c`. -/
private def scaleHom (c : k) : LaurentCoordinateAlgebra ι k →ₐ[k] LaurentCoordinateAlgebra ι k :=
  lift (fun i j ↦ c • coord i j) (exists_smul_coord_mem c)

private theorem scaleHom_coord (c : k) (i : ι) (j : ℤ) :
    scaleHom c (coord i j) = c • coord i j :=
  lift_coord _ i j

private theorem continuous_scaleHom (c : k) : Continuous (scaleHom (ι := ι) c) :=
  continuous_lift _

private theorem scaleHom_comp_scaleHom {c d : k} (h : d * c = 1) :
    (scaleHom (ι := ι) c).comp (scaleHom d) = AlgHom.id k _ := by
  refine algHom_ext_of_continuous ((continuous_scaleHom c).comp (continuous_scaleHom d))
    continuous_id fun i j ↦ ?_
  rw [AlgHom.comp_apply, scaleHom_coord, map_smul, scaleHom_coord, smul_smul, h, one_smul,
    AlgHom.id_apply]

/-- **Rescaling the Laurent series by a unit** `c` of `k`: the automorphism of the coordinate
algebra, as a topological algebra, sending every coordinate `q_(i,j)` to `c q_(i,j)`. -/
def scaleEquiv (c : kˣ) : LaurentCoordinateAlgebra ι k ≃A[k] LaurentCoordinateAlgebra ι k where
  toAlgEquiv := AlgEquiv.ofAlgHom (scaleHom c) (scaleHom ↑c⁻¹) (scaleHom_comp_scaleHom c.inv_mul)
    (scaleHom_comp_scaleHom c.mul_inv)
  -- the underlying functions of `AlgEquiv.ofAlgHom f g _ _` are `f` and `g` by construction
  continuous_toFun := continuous_scaleHom _
  continuous_invFun := continuous_scaleHom _

@[simp]
theorem scaleEquiv_coord (c : kˣ) (i : ι) (j : ℤ) :
    scaleEquiv c (coord i j) = (c : k) • coord i j :=
  -- `scaleEquiv c` is `scaleHom c` by construction
  scaleHom_coord (c : k) i j

@[simp]
theorem scaleEquiv_symm (c : kˣ) : (scaleEquiv (ι := ι) c).symm = scaleEquiv c⁻¹ :=
  -- both sides are `scaleHom ↑c⁻¹` by construction
  ContinuousAlgEquiv.ext (funext fun _ ↦ rfl)

/-- Rescaling the coordinates on a stage multiplies its variables by `c`. -/
theorem proj_scaleEquiv (c : kˣ) (N : ℕ) (x : LaurentCoordinateAlgebra ι k) :
    proj N (scaleEquiv c x) = rescale (fun _ ↦ (c : k)) (proj N x) := by
  let _ : TopologicalSpace (Stage ι k N) := ⊥
  have : DiscreteTopology (Stage ι k N) := ⟨rfl⟩
  have hproj : Continuous (proj (ι := ι) (k := k) N) :=
    (continuous_iff_exists_proj_eq_zero _).2 ⟨N, fun _ ↦ id⟩
  have hrescale : Continuous (rescale (fun _ ↦ (c : k)) : Stage ι k N →ₐ[k] Stage ι k N) :=
    continuous_of_discreteTopology
  let σ : LaurentCoordinateAlgebra ι k →A[k] LaurentCoordinateAlgebra ι k := scaleEquiv (ι := ι) c
  refine DFunLike.congr_fun (algHom_ext_of_continuous (φ := (proj N).comp σ.toAlgHom)
    (ψ := (rescale fun _ ↦ (c : k)).comp (proj N)) (hproj.comp σ.continuous)
    (hrescale.comp hproj) fun i j ↦ ?_) x
  by_cases h : -(N : ℤ) ≤ j
  · simp [σ, proj_coord_of_le i h, smul_eq_C_mul]
  · simp [σ, proj_coord_of_lt i (not_le.1 h)]

/-- Rescaling the coordinates preserves the kernels of the projections. -/
@[simp]
theorem proj_scaleEquiv_eq_zero_iff (c : kˣ) {N : ℕ} {x : LaurentCoordinateAlgebra ι k} :
    proj N (scaleEquiv c x) = 0 ↔ proj N x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [proj_scaleEquiv, h, map_zero]⟩
  rw [← (scaleEquiv c).symm_apply_apply x, scaleEquiv_symm, proj_scaleEquiv, h, map_zero]

/-- Evaluation at a tuple of Laurent series with bounded poles is continuous, for any topology on
the coefficient algebra. -/
theorem continuous_eval {R : Type*} [CommRing R] [Algebra k R] [tR : TopologicalSpace R]
    {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) : Continuous (eval (k := k) q hq) := by
  -- Evaluation is continuous for the discrete topology, hence for any topology.
  refine continuous_le_rng (bot_le : ⊥ ≤ tR) ?_
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact (continuous_iff_exists_proj_eq_zero _).2
    (hq.imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN)

/-- Let `φ` be a continuous homomorphism of coordinate algebras such that the values at `q` of the
images of the coordinates are the coefficients of the tuple `q'`. Then the value of `φ x` at `q` is
the value of `x` at `q'`. -/
theorem eval_apply_eq_eval {ι' R : Type*} [CommRing R] [Algebra k R] {q : ι → LaurentSeries R}
    {q' : ι' → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) (hq' : ∃ N, IsPoleBound q' N)
    {φ : LaurentCoordinateAlgebra ι' k →ₐ[k] LaurentCoordinateAlgebra ι k} (hφ : Continuous φ)
    (h : ∀ i j, eval q hq (φ (coord i j)) = (q' i).coeff j) (x : LaurentCoordinateAlgebra ι' k) :
    eval q hq (φ x) = eval q' hq' x := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact AlgHom.congr_fun (algHom_ext_of_continuous (φ := (eval q hq).comp φ)
    ((continuous_eval hq).comp hφ) (continuous_eval hq') fun i j ↦ by simp [h]) x

/-- The value of a rescaled function at `q` is the value of the function at `c q`. -/
@[simp]
theorem eval_scaleEquiv {R : Type*} [CommRing R] [Algebra k R] (c : kˣ) {q : ι → LaurentSeries R}
    (hq : ∃ N, IsPoleBound q N) (x : LaurentCoordinateAlgebra ι k) :
    eval q hq (scaleEquiv c x) =
      eval (fun i ↦ (c : k) • q i) (hq.imp fun _ h ↦ isPoleBound_iff.2 fun i j hj ↦ by
        simp [isPoleBound_iff.1 h i j hj]) x :=
  eval_apply_eq_eval hq _ (φ := (scaleEquiv c).toAlgEquiv.toAlgHom) (scaleEquiv c).continuous
    (fun i j ↦ by simp) x

/-- **Continuous characters are evaluations.** Every continuous `k`-algebra map from the coordinate
algebra to a discrete `k`-algebra is evaluation at a tuple of Laurent series with bounded poles. The
index type may be infinite. -/
theorem exists_eval_eq_of_continuous {R : Type*} [CommRing R] [Algebra k R] [TopologicalSpace R]
    [DiscreteTopology R] {χ : LaurentCoordinateAlgebra ι k →ₐ[k] R} (hχ : Continuous χ) :
    ∃ (q : ι → LaurentSeries R) (hq : ∃ N, IsPoleBound q N), eval q hq = χ := by
  obtain ⟨N, hN⟩ := (continuous_iff_exists_proj_eq_zero χ).1 hχ
  -- The character factors through the stage `N`; the tuple is the image of the generic one.
  let F : Stage ι k N →ₐ[k] R := χ.comp (stageLift N)
  have hF (x : LaurentCoordinateAlgebra ι k) : F (proj N x) = χ x := by
    rw [← sub_eq_zero, AlgHom.comp_apply, ← map_sub]
    exact hN _ (by rw [map_sub, proj_stageLift, sub_self])
  refine ⟨fun i ↦ (genericTuple ι k N i).map F, ⟨N, (isPoleBound_genericTuple ι k N).map F⟩,
    algHom_ext_of_continuous (continuous_eval _) hχ fun i j ↦ ?_⟩
  rw [eval_coord, HahnSeries.map_coeff, coeff_genericTuple, hF]

/-- **Tuples of Laurent series are the continuous characters.** For a finite index type and a
discrete `k`-algebra `R`, evaluation is a bijection from the `ι`-tuples of Laurent series over `R`
onto the continuous `k`-algebra maps from the coordinate algebra to `R`. The inverse sends a
character `χ` to the tuple with coefficients `coeff_j(q_i) = χ(q_(i,j))`. -/
def continuousCharacterEquiv [Finite ι] (R : Type*) [CommRing R] [Algebra k R]
    [TopologicalSpace R] [DiscreteTopology R] :
    (ι → LaurentSeries R) ≃ {χ : LaurentCoordinateAlgebra ι k →ₐ[k] R // Continuous χ} :=
  .ofBijective (fun q ↦ ⟨eval q (exists_isPoleBound q), continuous_eval _⟩)
    ⟨fun q q' h ↦ funext fun i ↦ HahnSeries.ext <| funext fun j ↦ by
      simpa using AlgHom.congr_fun (Subtype.ext_iff.1 h) (coord i j), fun χ ↦ by
      obtain ⟨q, _, hq⟩ := exists_eval_eq_of_continuous χ.property
      exact ⟨q, Subtype.ext hq⟩⟩

@[simp]
theorem continuousCharacterEquiv_apply_coe [Finite ι] {R : Type*} [CommRing R] [Algebra k R]
    [TopologicalSpace R] [DiscreteTopology R] (q : ι → LaurentSeries R) :
    (continuousCharacterEquiv (k := k) R q : LaurentCoordinateAlgebra ι k →ₐ[k] R) =
      eval q (exists_isPoleBound q) :=
  (rfl)

@[simp]
theorem coeff_continuousCharacterEquiv_symm_apply [Finite ι] {R : Type*} [CommRing R]
    [Algebra k R] [TopologicalSpace R] [DiscreteTopology R]
    (χ : {χ : LaurentCoordinateAlgebra ι k →ₐ[k] R // Continuous χ}) (i : ι) (j : ℤ) :
    ((continuousCharacterEquiv R).symm χ i).coeff j = χ.val (coord i j) := by
  rw [← eval_coord (k := k) (exists_isPoleBound _), ← continuousCharacterEquiv_apply_coe,
    Equiv.apply_symm_apply]

/-- **Continuous characters of an algebra isomorphic to the coordinate algebra.** Let `e` be an
isomorphism of topological algebras from the coordinate algebra of `ι`-tuples of Laurent series to
`S`, for a finite type `ι`. For a discrete `k`-algebra `R` the `ι`-tuples `q` of Laurent series over
`R` correspond to the continuous `k`-algebra maps `S → R`, by `q ↦ eval_q ∘ e⁻¹`. -/
def continuousCharacterEquivOfEquiv [Finite ι] {S : Type*} [Semiring S] [Algebra k S]
    [TopologicalSpace S] (e : LaurentCoordinateAlgebra ι k ≃A[k] S) (R : Type*) [CommRing R]
    [Algebra k R] [TopologicalSpace R] [DiscreteTopology R] :
    (ι → LaurentSeries R) ≃ {χ : S →ₐ[k] R // Continuous χ} :=
  (continuousCharacterEquiv (k := k) R).trans <|
    (e.toAlgEquiv.arrowCongr AlgEquiv.refl).subtypeEquiv fun χ ↦ by
      simpa [Function.comp_def, ← ContinuousAlgEquiv.symm_toAlgEquiv] using
        e.symm.comp_continuous_iff' (g := χ) |>.symm

@[simp]
theorem coe_continuousCharacterEquivOfEquiv_apply [Finite ι] {S : Type*} [Semiring S] [Algebra k S]
    [TopologicalSpace S] (e : LaurentCoordinateAlgebra ι k ≃A[k] S) {R : Type*} [CommRing R]
    [Algebra k R] [TopologicalSpace R] [DiscreteTopology R] (q : ι → LaurentSeries R) :
    (continuousCharacterEquivOfEquiv e R q : S →ₐ[k] R) =
      (eval q (exists_isPoleBound q)).comp e.symm.toAlgEquiv.toAlgHom := by
  ext z
  simp [continuousCharacterEquivOfEquiv, ← ContinuousAlgEquiv.symm_toAlgEquiv]

@[simp]
theorem coeff_continuousCharacterEquivOfEquiv_symm_apply [Finite ι] {S : Type*} [Semiring S]
    [Algebra k S] [TopologicalSpace S] (e : LaurentCoordinateAlgebra ι k ≃A[k] S) {R : Type*}
    [CommRing R] [Algebra k R] [TopologicalSpace R] [DiscreteTopology R]
    (χ : {χ : S →ₐ[k] R // Continuous χ}) (i : ι) (j : ℤ) :
    ((continuousCharacterEquivOfEquiv e R).symm χ i).coeff j = χ.val (e (coord i j)) := by
  obtain ⟨q, rfl⟩ := (continuousCharacterEquivOfEquiv e R).surjective χ
  rw [Equiv.symm_apply_apply, coe_continuousCharacterEquivOfEquiv_apply]
  exact ((congrArg _ (e.symm_apply_apply _)).trans (eval_coord _ i j)).symm

/-- **Functions are determined by their values.** Over an infinite domain `k`, two elements of the
coordinate algebra with the same value at every tuple of Laurent series over `k` with bounded poles
are equal. -/
theorem ext_of_forall_eval_eq [IsDomain k] [Infinite k] {x y : LaurentCoordinateAlgebra ι k}
    (h : ∀ (q : ι → LaurentSeries k) (hq : ∃ N, IsPoleBound q N), eval q hq x = eval q hq y) :
    x = y := by
  refine LaurentCoordinateAlgebra.ext fun N ↦ MvPolynomial.funext fun v ↦ ?_
  -- The point `v` of the stage `N` defines a continuous character, which is an evaluation.
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let χ : LaurentCoordinateAlgebra ι k →ₐ[k] k := (aeval v).comp (proj N)
  obtain ⟨q, hq, hv⟩ := exists_eval_eq_of_continuous (χ := χ)
    ((continuous_iff_exists_proj_eq_zero _).2 ⟨N, fun x hx ↦ by simp [χ, hx]⟩)
  simpa [hv, χ, aeval_eq_eval] using h q hq

/-! ### Pullback along maps of tuples -/

section Pullback

variable {κ : Type*} (η : ∀ N, κ → LaurentSeries (Stage ι k N))
  (hb : ∀ N, ∃ M, IsPoleBound (η N) M)
  (hη : ∀ N j, (η (N + 1) j).map (stageRestrict (k := k) N.le_succ) = η N j)

/-- **Pullback of functions along a map of tuples.** A compatible family of `κ`-tuples of Laurent
series with bounded poles over the stages of the `ι`-tuples is a map from the ind-affine space of
`ι`-tuples to that of `κ`-tuples: its value at a tuple `q` with poles bounded by `N` is the image of
`η N` under evaluation at `q`. This is the homomorphism `f ↦ f ∘ η` of coordinate algebras
(`TauCeti.LaurentCoordinateAlgebra.eval_pullback`). For a map of tuples which is defined over every
`k`-algebra and natural, one takes as `η N` its value at the generic tuple. For finite `κ` the
hypothesis `hb` holds by `TauCeti.LaurentCoordinateAlgebra.exists_isPoleBound`. -/
def pullback : LaurentCoordinateAlgebra κ k →ₐ[k] LaurentCoordinateAlgebra ι k :=
  (AlgHom.pi fun N ↦ eval (η N) (hb N)).codRestrict
    (compatibleSubalgebra ι k) fun x ↦ mem_compatibleSubalgebra.2 fun N ↦ by
      rw [AlgHom.pi_apply, AlgHom.pi_apply, ← AlgHom.comp_apply, ← eval_map]
      simp only [hη]

/-- The image of `f ∘ η` in the stage `N` is the value of `f` at the tuple `η N`. -/
@[simp]
theorem proj_pullback (N : ℕ) (x : LaurentCoordinateAlgebra κ k) :
    proj N (pullback η hb hη x) = eval (η N) (hb N) x :=
  (rfl)

/-- **The values of the pullback**: the value of `f ∘ η` at a tuple `q` with poles bounded by `N` is
the value of `f` at the image of `η N` under evaluation at `q`. -/
theorem eval_pullback {R : Type*} [CommRing R] [Algebra k R] {q : ι → LaurentSeries R}
    (hq : ∃ N, IsPoleBound q N) {N : ℕ} (hN : IsPoleBound q N) (x : LaurentCoordinateAlgebra κ k) :
    eval q hq (pullback η hb hη x) =
      eval (fun j ↦ (η N j).map (stageEval (k := k) q N)) ((hb N).imp fun _ h ↦ h.map _) x := by
  rw [eval_eq_comp hq hN, AlgHom.comp_apply, proj_pullback, ← AlgHom.comp_apply, ← eval_map]

/-- Pullback along a map of tuples is continuous. -/
theorem continuous_pullback : Continuous (pullback η hb hη) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, hasBasis_nhds_zero.tendsto_right_iff]
  intro N _
  obtain ⟨M, hM⟩ := hb N
  filter_upwards [hasBasis_nhds_zero.mem_of_mem (i := M) trivial] with x hx
  exact (proj_pullback η hb hη N x).trans (eval_eq_zero_of_proj_eq_zero _ hM hx)

end Pullback

/-! ### Extension of linear maps from the polynomials -/

section ExtendLinear

variable {M : Type*} [AddCommGroup M] [Module k M] [UniformSpace M] [IsUniformAddGroup M]
  [ContinuousConstSMul k M] [CompleteSpace M] [T2Space M]

private theorem existsUnique_extension_ofMvPolynomial (φ : MvPolynomial (ι × ℤ) k →ₗ[k] M)
    (hφ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f, proj N (ofMvPolynomial ι k f) = 0 → φ f ∈ U) :
    ∃! g : LaurentCoordinateAlgebra ι k →L[k] M,
      ∀ f, g ((ofMvPolynomial ι k).toLinearMap f) = φ f :=
  φ.existsUnique_continuousLinearMap_extension _ denseRange_ofMvPolynomial <|
    (hasBasis_nhds_zero.comap _).tendsto_left_iff.2 fun U hU ↦
      (hφ U hU).imp fun _ hN ↦ ⟨trivial, hN⟩

/-- **Extension of linear maps from the polynomials.** A `k`-linear map from the polynomials in all
the coordinates to a complete Hausdorff `k`-module extends to a continuous linear map on the
coordinate algebra, as soon as it is small on the polynomials which vanish in a high stage. -/
def extendLinear (φ : MvPolynomial (ι × ℤ) k →ₗ[k] M)
    (hφ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f, proj N (ofMvPolynomial ι k f) = 0 → φ f ∈ U) :
    LaurentCoordinateAlgebra ι k →L[k] M :=
  (existsUnique_extension_ofMvPolynomial φ hφ).choose

/-- The extension of a linear map agrees with it on the polynomials. -/
@[simp]
theorem extendLinear_ofMvPolynomial {φ : MvPolynomial (ι × ℤ) k →ₗ[k] M}
    (hφ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f, proj N (ofMvPolynomial ι k f) = 0 → φ f ∈ U)
    (f : MvPolynomial (ι × ℤ) k) : extendLinear φ hφ (ofMvPolynomial ι k f) = φ f :=
  (existsUnique_extension_ofMvPolynomial φ hφ).choose_spec.1 f

end ExtendLinear

/-- Two continuous linear maps from the coordinate algebra to a Hausdorff module are equal if they
agree on the monomials in the coordinates. -/
theorem linearMap_ext_of_continuous {M : Type*} [AddCommMonoid M] [Module k M] [TopologicalSpace M]
    [T2Space M] {φ ψ : LaurentCoordinateAlgebra ι k →ₗ[k] M} (hφ : Continuous φ)
    (hψ : Continuous ψ)
    (h : ∀ m, φ (ofMvPolynomial ι k (monomial m 1)) = ψ (ofMvPolynomial ι k (monomial m 1))) :
    φ = ψ := by
  have hpoly : φ ∘ₗ (ofMvPolynomial ι k).toLinearMap = ψ ∘ₗ (ofMvPolynomial ι k).toLinearMap :=
    (basisMonomials (ι × ℤ) k).ext fun m ↦ by simpa using h m
  exact DFunLike.coe_injective <| denseRange_ofMvPolynomial.equalizer hφ hψ <|
    funext (LinearMap.congr_fun hpoly)

end LaurentCoordinateAlgebra

end TauCeti
