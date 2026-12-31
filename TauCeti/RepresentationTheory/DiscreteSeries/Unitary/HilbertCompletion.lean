/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm.Completion
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.SmoothVectors
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# The Hilbert space completion of a unitary representation of exponent `A`

Let `π` be a unitary representation of exponent `A` of `U(J)` on a normed space `X`, with
invariant form `B` (`TauCeti.DiscreteSeries.IsUnitaryRep A π B`). As `B` is hermitian and positive
definite, `X` embeds by `j` as a dense subspace of the Hilbert space completion `ℋ_B` of `X` for
the norm `B(x, x)^{1/2}` (`ContinuousLinearMap.HilbertCompletion`). Each operator `π g` preserves
`B`, so it extends to a unitary operator `π_ℋ g` of `ℋ_B`
(`ContinuousLinearMap.hilbertCompletionHom`), and these form a strongly continuous unitary
representation `π_ℋ` of `U(J)` on `ℋ_B`. Derivatives along a linear map `ι : M → X` and the
operators `π(f) = ∫ f(g) π(g) dμ(g)` carry over from `π` to `π_ℋ` through `j`. As `ℋ_B` depends
only on `B`, two representations with the same invariant form act on the same space.

As `j` intertwines `π` with `π_ℋ`, it carries smooth vectors of `π` to smooth vectors of `π_ℋ`
(`ContIntertwiningMap.mapLieSmoothVectors`). For a Hermitian involution `J` and a Lie group
structure on `U(J)`, a derivative of `π` along `ι` agrees after `j` with the `𝔤𝔩_n`-module
`ContRepresentation.unitaryDerivedAction` of smooth vectors of `π_ℋ`, at every vector whose image
in `ℋ_B` is smooth; and the smooth vectors of `π_ℋ` are dense
(`ContRepresentation.dense_lieSmoothVectors`, as `ℋ_B` is complete).

## Main definitions

* `TauCeti.DiscreteSeries.IsUnitaryRep.hilbertRep`: the representation `π_ℋ` of `U(J)` on `ℋ_B`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.toHilbertCompletionIntertwiningMap`: `j` as a continuous
  intertwiner from `π` to `π_ℋ`.

## Main results

* `TauCeti.DiscreteSeries.IsUnitaryRep.hilbertRep_toHilbertCompletion`: `π_ℋ g (j x) = j (π g x)`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.isUnitary_hilbertRep`: `π_ℋ` is unitary, so each `π_ℋ g`
  is a unitary operator of `ℋ_B`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.continuous_toStrongUnitaryHom_hilbertRep`: `π_ℋ` is
  continuous into the unitary group of `ℋ_B` with the strong operator topology.
* `TauCeti.DiscreteSeries.IsUnitaryRep.isUnitaryRep_hilbertRep`: `π_ℋ` is a unitary representation
  of exponent `0` whose invariant form is the inner product of `ℋ_B`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.commute_hilbertRep_iff`: operators of two unitary
  representations with invariant form `B` commute on `ℋ_B` exactly when they commute on `X`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.exists_norm_hilbertRep_le`: `π_ℋ` keeps the growth
  `‖π_ℋ g‖ ≤ C ‖g‖ ^ A` of `π`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.isDerivedAction_hilbertRep`: if `ρ` is the derivative of
  `π` along `ι`, it is the derivative of `π_ℋ` along `j ∘ ι`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.toHilbertCompletion_apply_eq_unitaryDerivedAction`: for a
  Hermitian involution `J`, if `ρ` is the derivative of `π` along `ι` and `j (ι v)` is a smooth
  vector `w` of `π_ℋ`, then `j (ι (ρ Z v))` is the `𝔤𝔩_n`-module of smooth vectors of `π_ℋ` at `Z`
  and `w`.
* `TauCeti.DiscreteSeries.IsUnitaryRep.toHilbertCompletion_pointwiseIntegral`: for `X` complete and
  `g ↦ f(g) ‖g‖ ^ A` integrable, `j (π(f) x) = π_ℋ(f) (j x)`.

## References

* Unitary representations of exponent `A`, derivatives along `ι` and the operators `π(f)` are
  those of `TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Representation`; the strong
  operator topology on the unitary group is that of
  `TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic`.
* Smooth vectors and their `𝔤𝔩_n`-module are those of
  `TauCeti.RepresentationTheory.DiscreteSeries.Unitary.SmoothVectors`.
-/

public noncomputable section

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DiscreteSeries.IsUnitaryRep

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {A : ℕ} {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X} {B : X →L⋆[ℂ] X →L[ℂ] ℂ}
  (hπ : IsUnitaryRep A π B)

/-! ### The representation on `ℋ_B` -/

/-- The representation `π_ℋ` of `U(J)` on `ℋ_B`: the extension
`ContinuousLinearMap.hilbertCompletionHom` of `π` to `ℋ_B`, so that `π_ℋ g (j x) = j (π g x)`
(`TauCeti.DiscreteSeries.IsUnitaryRep.hilbertRep_toHilbertCompletion`). -/
def hilbertRep : Matrix.unitaryGroupOf J →*
    B.HilbertCompletion hπ.conj_symm hπ.pos →L[ℂ] B.HilbertCompletion hπ.conj_symm hπ.pos :=
  B.hilbertCompletionHom hπ.conj_symm hπ.pos π hπ.invariant

/-- `π_ℋ g` extends `π g`: `π_ℋ g (j x) = j (π g x)`. -/
@[simp]
theorem hilbertRep_toHilbertCompletion (g : Matrix.unitaryGroupOf J) (x : X) :
    hπ.hilbertRep g (B.toHilbertCompletion hπ.conj_symm hπ.pos x) =
      B.toHilbertCompletion hπ.conj_symm hπ.pos (π g x) :=
  -- `π_ℋ` is `hilbertCompletionHom π` by definition
  ContinuousLinearMap.hilbertCompletionHom_toHilbertCompletion π hπ.invariant g x

/-- Operators of two unitary representations of possibly different unitary groups and exponents
with the same invariant form commute on the common Hilbert completion exactly when they commute
on the original normed space. -/
theorem commute_hilbertRep_iff {n' : Type*} [Fintype n'] [DecidableEq n']
    {J' : Matrix n' n' ℂ} {A' : ℕ} {π' : Matrix.unitaryGroupOf J' →* X →L[ℂ] X}
    (hπ' : IsUnitaryRep A' π' B) (g : Matrix.unitaryGroupOf J) (g' : Matrix.unitaryGroupOf J') :
    Commute (hπ.hilbertRep g) (hπ'.hilbertRep g') ↔ Commute (π g) (π' g') := by
  simpa only [hilbertRep] using
    ContinuousLinearMap.commute_hilbertCompletionHom_iff (hB := hπ.conj_symm) (hpos := hπ.pos)
      π π' hπ.invariant hπ'.invariant g g'

/-- The embedding `j : X → ℋ_B` as a continuous intertwiner from `π` to `π_ℋ`: the intertwiner
`ContinuousLinearMap.toHilbertCompletionIntertwiningMap` of `π`. Through
`ContIntertwiningMap.mapLieSmoothVectors` it carries smooth vectors of `π` to smooth vectors of
`π_ℋ`. -/
def toHilbertCompletionIntertwiningMap : ContIntertwiningMap
    (ContRepresentation.ofMonoidHom π) (ContRepresentation.ofMonoidHom hπ.hilbertRep) :=
  -- `π_ℋ` is `hilbertCompletionHom π` by definition
  B.toHilbertCompletionIntertwiningMap hπ.conj_symm hπ.pos π hπ.invariant

/-- The intertwiner `toHilbertCompletionIntertwiningMap` is `j` on vectors. -/
@[simp]
theorem toHilbertCompletionIntertwiningMap_apply (x : X) :
    hπ.toHilbertCompletionIntertwiningMap x = B.toHilbertCompletion hπ.conj_symm hπ.pos x :=
  ContinuousLinearMap.toHilbertCompletionIntertwiningMap_apply π hπ.invariant x

/-- Each operator `π_ℋ g` of `ℋ_B` is an isometry: `‖π_ℋ g f‖ = ‖f‖`. -/
@[simp]
theorem norm_hilbertRep_apply (g : Matrix.unitaryGroupOf J)
    (f : B.HilbertCompletion hπ.conj_symm hπ.pos) : ‖hπ.hilbertRep g f‖ = ‖f‖ :=
  -- `π_ℋ` is `hilbertCompletionHom π` by definition
  ContinuousLinearMap.norm_hilbertCompletionHom_apply π hπ.invariant g f

/-- The representation `π_ℋ` of `U(J)` on `ℋ_B` is unitary: each `π_ℋ g` preserves the inner
product, and so is a unitary operator of `ℋ_B` (`ContRepresentation.IsUnitary.mem_unitary`). -/
theorem isUnitary_hilbertRep : (ContRepresentation.ofMonoidHom hπ.hilbertRep).IsUnitary :=
  -- `ContRepresentation.ofMonoidHom hπ.hilbertRep g` is `hπ.hilbertRep g` by definition
  (ContRepresentation.isUnitary_iff_norm_map _).2 hπ.norm_hilbertRep_apply

/-- The representation `π_ℋ` of `U(J)` on `ℋ_B` is a unitary representation of exponent `0` whose
invariant form is the inner product of `ℋ_B`. In particular it is strongly continuous: every orbit
`g ↦ π_ℋ g f` is continuous. -/
theorem isUnitaryRep_hilbertRep : IsUnitaryRep 0 hπ.hilbertRep (innerSL ℂ) :=
  isUnitaryRep_of_isUnitary hπ.isUnitary_hilbertRep fun f ↦
    -- the orbits of vectors of `X` are `g ↦ j (π g x)`, and the operators `π_ℋ g` have norm `≤ 1`
    ContinuousLinearMap.continuous_apply_of_dense (f := hπ.hilbertRep)
      ContinuousLinearMap.denseRange_toHilbertCompletion hπ.isUnitary_hilbertRep.norm_le_one (by
        rintro _ ⟨x, rfl⟩
        simp only [hilbertRep_toHilbertCompletion]
        exact (B.toHilbertCompletion hπ.conj_symm hπ.pos).continuous.comp (hπ.continuous x)) f

/-- The representation `π_ℋ` of `U(J)` on `ℋ_B` is continuous into the unitary group of `ℋ_B` with
the strong operator topology. -/
theorem continuous_toStrongUnitaryHom_hilbertRep :
    Continuous hπ.isUnitary_hilbertRep.toStrongUnitaryHom :=
  -- the orbits of `ContRepresentation.ofMonoidHom hπ.hilbertRep` are those of `hπ.hilbertRep`, by
  -- definition
  hπ.isUnitary_hilbertRep.continuous_toStrongUnitaryHom_iff.2 hπ.isUnitaryRep_hilbertRep.continuous

/-! ### Derivatives and integrated operators -/

/-- If the `𝔤𝔩_n`-module `ρ` on `M` is the derivative of `π` along `ι : M → X`, it is the
derivative of the representation `π_ℋ` on `ℋ_B` along `j ∘ ι`. -/
theorem isDerivedAction_hilbertRep {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : M →ₗ[ℂ] X}
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} (hd : IsDerivedAction π ι ρ) :
    IsDerivedAction hπ.hilbertRep
      ((B.toHilbertCompletion hπ.conj_symm hπ.pos).toLinearMap ∘ₗ ι) ρ :=
  hd.continuousLinearMap_comp _ hπ.hilbertRep_toHilbertCompletion

section SmoothVectors

open Matrix
open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H (unitaryGroupOf J)] [LieGroup I ∞ (unitaryGroupOf J)]
  (hJ : Jᴴ = J) (hJJ : J * J = 1)

/-- **After `j ∘ ι`, derivatives along `ι` agree with the `𝔤𝔩_n`-module of smooth vectors of
`π_ℋ` at vectors with smooth image.** Let `J` be a Hermitian involution, `U(J)` carry a Lie
group structure for its subspace topology, and `ρ` be the derivative of `π` along `ι : M → X`. If
`j (ι v)` is a smooth vector `w` of the representation `π_ℋ` on `ℋ_B`, then
`j (ι (ρ Z v)) = π_ℋ.unitaryDerivedAction I hJ hJJ Z w` for every complex matrix `Z`. For `ι` the
inclusion of the smooth vectors of `π` and `w` the image of `v` under
`hπ.toHilbertCompletionIntertwiningMap.mapLieSmoothVectors`, this is also
`ContIntertwiningMap.mapLieSmoothVectors_unitaryDerivedAction`. -/
theorem toHilbertCompletion_apply_eq_unitaryDerivedAction {M : Type*} [AddCommGroup M]
    [Module ℂ M] {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}
    (hd : IsDerivedAction π ι ρ) {v : M}
    {w : ContRepresentation.lieSmoothVectors I (ContRepresentation.ofMonoidHom hπ.hilbertRep)}
    (hw : B.toHilbertCompletion hπ.conj_symm hπ.pos (ι v) = w) (Z : Matrix n n ℂ) :
    B.toHilbertCompletion hπ.conj_symm hπ.pos (ι (ρ Z v)) =
      (ContRepresentation.ofMonoidHom hπ.hilbertRep).unitaryDerivedAction I hJ hJJ Z w :=
  -- `ρ` is the derivative of `π_ℋ` along `j ∘ ι`, and the `𝔤𝔩_n`-module of smooth vectors of
  -- `π_ℋ` is its derivative along their inclusion; `(ContRepresentation.ofMonoidHom f).toMonoidHom`
  -- is `f`, and `hw` is `(j ∘ ι) v = w` in `ℋ_B`, by definition
  (hπ.isDerivedAction_hilbertRep hd).unique hJ hJJ
    ((ContRepresentation.ofMonoidHom hπ.hilbertRep).isDerivedAction_unitaryDerivedAction I hJ hJJ)
    hw Z

end SmoothVectors

section Integrated

open scoped Matrix.Norms.L2Operator

/-- The representation `π_ℋ` on `ℋ_B` keeps the growth of `π`: `‖π_ℋ g‖ ≤ C ‖g‖ ^ A` for a
constant `C`, where `‖g‖` is the operator norm of the matrix `g`. -/
theorem exists_norm_hilbertRep_le :
    ∃ C : ℝ, ∀ g, ‖hπ.hilbertRep g‖ ≤ C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A := by
  obtain ⟨C, hC⟩ := hπ.growth
  by_cases hX : ∃ x : X, x ≠ 0
  · -- `‖j x‖ = ‖j (π g x)‖ ≤ ‖j‖ C ‖g‖ ^ A ‖x‖` for `x ≠ 0` bounds `‖g‖ ^ A` below
    obtain ⟨x, hx⟩ := hX
    have hjx : 0 < ‖B.toHilbertCompletion hπ.conj_symm hπ.pos x‖ := norm_pos_iff.2
      ((map_ne_zero_iff _ ContinuousLinearMap.toHilbertCompletion_injective).2 hx)
    refine ⟨‖B.toHilbertCompletion hπ.conj_symm hπ.pos‖ * C * ‖x‖ /
        ‖B.toHilbertCompletion hπ.conj_symm hπ.pos x‖,
      fun g ↦ (hπ.isUnitary_hilbertRep.norm_le_one g).trans ?_⟩
    rw [div_mul_eq_mul_div, one_le_div hjx]
    calc ‖B.toHilbertCompletion hπ.conj_symm hπ.pos x‖
        = ‖B.toHilbertCompletion hπ.conj_symm hπ.pos (π g x)‖ := by
          rw [← hπ.hilbertRep_toHilbertCompletion, norm_hilbertRep_apply]
      _ ≤ ‖B.toHilbertCompletion hπ.conj_symm hπ.pos‖ *
          (C * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A * ‖x‖) := by
          grw [(B.toHilbertCompletion hπ.conj_symm hπ.pos).le_opNorm,
            (π g).le_of_opNorm_le (hC g)]
      _ = _ := by ring
  · -- if `X = 0`, then every `π_ℋ g` vanishes on the dense range of `j`
    push Not at hX
    refine ⟨0, fun g ↦ ?_⟩
    have h : hπ.hilbertRep g = 0 :=
      ContinuousLinearMap.ext_toHilbertCompletion fun x ↦ by simp [hX x]
    rw [h, ContinuousLinearMap.opNorm_zero, zero_mul]

variable [MeasurableSpace (Matrix.unitaryGroupOf J)]
  [OpensMeasurableSpace (Matrix.unitaryGroupOf J)]
  {μ : Measure (Matrix.unitaryGroupOf J)} {f : Matrix.unitaryGroupOf J → ℂ}

/-- The operator `π(f) = ∫ f(g) π(g) dμ(g)` of a Banach space `X` is the restriction to `X` of the
operator `π_ℋ(f) = ∫ f(g) π_ℋ(g) dμ(g)` of `ℋ_B`: `j (π(f) x) = π_ℋ(f) (j x)`, for
`g ↦ f(g) ‖g‖ ^ A` integrable. -/
theorem toHilbertCompletion_pointwiseIntegral [CompleteSpace X]
    (hf : Integrable (fun g ↦ f g * ‖((g : GL n ℂ) : Matrix n n ℂ)‖ ^ A) μ) (x : X) :
    B.toHilbertCompletion hπ.conj_symm hπ.pos
        (ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • π g) x) =
      ContinuousLinearMap.pointwiseIntegral μ (fun g ↦ f g • hπ.hilbertRep g)
        (B.toHilbertCompletion hπ.conj_symm hπ.pos x) := by
  obtain ⟨C, hC⟩ := hπ.exists_norm_hilbertRep_le
  rw [hπ.map_pointwiseIntegral hf, ContinuousLinearMap.pointwiseIntegral_apply
    (integrable_smul_apply_of_norm_le hπ.isUnitaryRep_hilbertRep.continuous hC hf)]
  simp

end Integrated

end TauCeti.DiscreteSeries.IsUnitaryRep
