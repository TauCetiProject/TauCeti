/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.Representation
public import TauCeti.RepresentationTheory.Quiver.Representation.Comparison
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory

/-!
# The short exact sequence `0 → S₂ → P₁ → S₁ → 0` of the `A₂` quiver

The `A₂` quiver `• → •` is the generalized Kronecker quiver `Quiver.Kronecker A` on a one-element
arrow type `A`. This file builds the short exact sequence

`0 ⟶ S₂ ⟶ P₁ ⟶ S₁ ⟶ 0`

of its representations over a field `k`, where `S₁ = (k → 0)` and `S₂ = (0 → k)` are the simples at
the source and the target and `P₁ = (k →^{id} k)` is the projective at the source.
`TauCeti.RepresentationTheory.Quiver.Kronecker.AlmostSplit` proves that it is an almost-split
sequence, which is the reason for the name `TauCeti.kroneckerARSequence`, and
`TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Representation` restricts it to the
finite-dimensional representations.

## Main definitions

* `TauCeti.kroneckerProjSrcEquiv` and `TauCeti.kroneckerProjTgtEquiv`: the two vertex spaces of
  `P₁` as the base field, the trivial path and the arrow being their basis vectors.
* `TauCeti.kroneckerSimpleTgtToIndecProjRep`: the inclusion `S₂ ↪ P₁`.
* `TauCeti.kroneckerARSequence`: the short complex `0 ⟶ S₂ ⟶ P₁ ⟶ S₁ ⟶ 0`.

## Main results

* `TauCeti.shortExact_kroneckerARSequence`: **the sequence is short exact**, the inclusion being a
  kernel of the projection.

## References

See Assem--Simson--Skowroński, *Elements of the Representation Theory of Associative Algebras I*,
Ch. III, and Schiffler, *Quiver Representations*, Ch. 3.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Quiver.Kronecker

universe u

variable (k : Type u) [Field k] (A : Type)

/-! ### The two vertex spaces of `P₁` -/

/-- The vector space `(P₁)₁` that the projective `P₁` of the `A₂` quiver puts at the source is a
line: the trivial path is its only basis vector. -/
noncomputable def kroneckerProjSrcEquiv :
    (indecProjRep k (Quiver.Kronecker A) src).obj src ≃ₗ[k] k :=
  (indecProjRepBasis k src src).repr.trans (Finsupp.uniqueLinearEquiv k k Quiver.Path.nil)

variable [Unique A]

/-- The vector space `(P₁)₂` that the projective `P₁` of the `A₂` quiver puts at the target is a
line: the single arrow is its only basis vector. -/
noncomputable def kroneckerProjTgtEquiv :
    (indecProjRep k (Quiver.Kronecker A) src).obj tgt ≃ₗ[k] k :=
  (indecProjRepBasis k src tgt).repr.trans (Finsupp.uniqueLinearEquiv k k (arrowPath default))

variable {k A}

omit [Unique A] in
/-- `TauCeti.kroneckerProjSrcEquiv` reads off the coordinate at the trivial path. -/
theorem kroneckerProjSrcEquiv_def : kroneckerProjSrcEquiv k A =
    (indecProjRepBasis k src src).repr.trans (Finsupp.uniqueLinearEquiv k k Quiver.Path.nil) :=
  (rfl)

/-- `TauCeti.kroneckerProjTgtEquiv` reads off the coordinate at the arrow. -/
theorem kroneckerProjTgtEquiv_def : kroneckerProjTgtEquiv k A =
    (indecProjRepBasis k src tgt).repr.trans
      (Finsupp.uniqueLinearEquiv k k (arrowPath default)) :=
  (rfl)

omit [Unique A] in
/-- The identification of `(P₁)₁` with the base field sends its basis vector to `1`. -/
@[simp]
theorem kroneckerProjSrcEquiv_basis (p : Quiver.Path (src : Quiver.Kronecker A) src) :
    kroneckerProjSrcEquiv k A (indecProjRepBasis k src src p) = 1 := by
  rw [kroneckerProjSrcEquiv_def]
  simp [Subsingleton.elim p Quiver.Path.nil]

/-- The identification of `(P₁)₂` with the base field sends its basis vector to `1`. -/
@[simp]
theorem kroneckerProjTgtEquiv_basis (p : Quiver.Path (src : Quiver.Kronecker A) tgt) :
    kroneckerProjTgtEquiv k A (indecProjRepBasis k src tgt p) = 1 := by
  rw [kroneckerProjTgtEquiv_def]
  simp [Subsingleton.elim p (arrowPath default)]

/-- **The arrow of the `A₂` quiver acts on `P₁` by the identity**, read through the two
identifications of its vertex spaces with the base field. -/
@[simp]
theorem kroneckerProjTgtEquiv_map (a : A)
    (x : (indecProjRep k (Quiver.Kronecker A) src).obj src) :
    kroneckerProjTgtEquiv k A ((indecProjRep k (Quiver.Kronecker A) src).map (arrowPath a) x)
      = kroneckerProjSrcEquiv k A x := by
  have h : (kroneckerProjTgtEquiv k A).toLinearMap ∘ₗ
      ((indecProjRep k (Quiver.Kronecker A) src).map (arrowPath a)).hom
        = (kroneckerProjSrcEquiv k A).toLinearMap :=
    Module.Basis.ext (indecProjRepBasis k src src) fun p ↦ by
      simp [indecProjRep_map_basis]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using LinearMap.congr_fun h x

/-! ### The two maps of the sequence -/

variable (k A) in
/-- **The inclusion `S₂ ↪ P₁`** of the vertex simple at the target of the `A₂` quiver into the
vertex projective at its source: the zero map at the source, and the identification of the two
lines at the target. -/
noncomputable def kroneckerSimpleTgtToIndecProjRep :
    simpleRep k (Quiver.Kronecker A) tgt ⟶ indecProjRep k (Quiver.Kronecker A) src :=
  kroneckerHom 0
    (ModuleCat.ofHom ((kroneckerProjTgtEquiv k A).symm.toLinearMap ∘ₗ
      (simpleRepSelfEquiv k tgt).toLinearMap))
    fun _ ↦ (isZero_simpleRep_obj src_ne_tgt).eq_of_src _ _

/-- The inclusion `S₂ ↪ P₁` is given by its maps at the two vertices. -/
theorem kroneckerSimpleTgtToIndecProjRep_def : kroneckerSimpleTgtToIndecProjRep k A =
    kroneckerHom 0
      (ModuleCat.ofHom ((kroneckerProjTgtEquiv k A).symm.toLinearMap ∘ₗ
        (simpleRepSelfEquiv k tgt).toLinearMap))
      fun _ ↦ (isZero_simpleRep_obj src_ne_tgt).eq_of_src _ _ :=
  (rfl)

/-- At the source, the inclusion `S₂ ↪ P₁` is the zero map, its source vertex space being zero. -/
@[simp]
theorem kroneckerSimpleTgtToIndecProjRep_app_src :
    (kroneckerSimpleTgtToIndecProjRep k A).app src = 0 := by
  rw [kroneckerSimpleTgtToIndecProjRep_def, kroneckerHom_app_src]

/-- At the target, the inclusion `S₂ ↪ P₁` identifies the two lines. -/
@[simp]
theorem kroneckerSimpleTgtToIndecProjRep_app_tgt :
    (kroneckerSimpleTgtToIndecProjRep k A).app tgt
      = ModuleCat.ofHom ((kroneckerProjTgtEquiv k A).symm.toLinearMap ∘ₗ
        (simpleRepSelfEquiv k tgt).toLinearMap) := by
  rw [kroneckerSimpleTgtToIndecProjRep_def, kroneckerHom_app_tgt]

/-- The value of the inclusion `S₂ ↪ P₁` at the target, on an element. -/
theorem kroneckerSimpleTgtToIndecProjRep_app_tgt_apply
    (x : (simpleRep k (Quiver.Kronecker A) tgt).obj tgt) :
    (kroneckerSimpleTgtToIndecProjRep k A).app tgt x
      = (kroneckerProjTgtEquiv k A).symm (simpleRepSelfEquiv k tgt x) := by
  rw [kroneckerSimpleTgtToIndecProjRep_app_tgt, ModuleCat.ofHom_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]

/-- The inclusion `S₂ ↪ P₁` followed by the surjection `P₁ ↠ S₁` is zero: at each of the two
vertices, one of the two simples vanishes. -/
@[reassoc (attr := simp)]
theorem kroneckerSimpleTgtToIndecProjRep_comp_indecProjRepToSimpleRep :
    kroneckerSimpleTgtToIndecProjRep k A ≫ indecProjRepToSimpleRep k src = 0 := by
  refine kroneckerRep_hom_ext ?_ ?_
  · refine ((NatTrans.comp_app _ _ _).trans ?_).trans (NatTrans.app_zero _).symm
    rw [kroneckerSimpleTgtToIndecProjRep_app_src, zero_comp]
  · exact (isZero_simpleRep_obj src_ne_tgt.symm).eq_of_tgt _ _

/-! ### The sequence -/

variable (k A) in
/-- **The Auslander--Reiten sequence of the `A₂` quiver** `0 ⟶ S₂ ⟶ P₁ ⟶ S₁ ⟶ 0`. -/
-- `@[expose]` is needed by the *statements* of `kroneckerARSequence_f` and `kroneckerARSequence_g`
-- below: they compare a morphism of `(kroneckerARSequence k A).X₁ ⟶ (kroneckerARSequence k A).X₂`
-- with one of `S₂ ⟶ P₁`, and those hom-types agree only once the body reduces.
@[expose] noncomputable def kroneckerARSequence : ShortComplex (QuiverRep k (Quiver.Kronecker A)) :=
  ShortComplex.mk (kroneckerSimpleTgtToIndecProjRep k A) (indecProjRepToSimpleRep k src)
    kroneckerSimpleTgtToIndecProjRep_comp_indecProjRepToSimpleRep

variable (k A) in
/-- The Auslander--Reiten sequence is made of the inclusion `S₂ ↪ P₁` and the surjection
`P₁ ↠ S₁`. -/
theorem kroneckerARSequence_def : kroneckerARSequence k A =
    ShortComplex.mk (kroneckerSimpleTgtToIndecProjRep k A) (indecProjRepToSimpleRep k src)
      kroneckerSimpleTgtToIndecProjRep_comp_indecProjRepToSimpleRep :=
  (rfl)

/-- The left-hand end of the sequence is the vertex simple at the target. -/
@[simp]
theorem kroneckerARSequence_X₁ :
    (kroneckerARSequence k A).X₁ = simpleRep k (Quiver.Kronecker A) tgt := rfl

/-- The middle term of the sequence is the vertex projective at the source. -/
@[simp]
theorem kroneckerARSequence_X₂ :
    (kroneckerARSequence k A).X₂ = indecProjRep k (Quiver.Kronecker A) src := rfl

/-- The right-hand end of the sequence is the vertex simple at the source. -/
@[simp]
theorem kroneckerARSequence_X₃ :
    (kroneckerARSequence k A).X₃ = simpleRep k (Quiver.Kronecker A) src := rfl

/-- The first map of the sequence is the inclusion `S₂ ↪ P₁`. -/
@[simp]
theorem kroneckerARSequence_f :
    (kroneckerARSequence k A).f = kroneckerSimpleTgtToIndecProjRep k A := rfl

/-- The second map of the sequence is the canonical surjection `P₁ ↠ S₁`. -/
@[simp]
theorem kroneckerARSequence_g :
    (kroneckerARSequence k A).g = indecProjRepToSimpleRep k src := rfl

/-- **The projection `P₁ ↠ S₁` is the identification of the two lines at the source**, read through
`TauCeti.simpleRepSelfEquiv` and `TauCeti.kroneckerProjSrcEquiv`. -/
theorem simpleRepSelfEquiv_kroneckerARSequence_g_app_src
    (y : (indecProjRep k (Quiver.Kronecker A) src).obj src) :
    simpleRepSelfEquiv k src ((kroneckerARSequence k A).g.app src y)
      = kroneckerProjSrcEquiv k A y := by
  have h : (simpleRepSelfEquiv k src).toLinearMap ∘ₗ ((kroneckerARSequence k A).g.app src).hom
      = (kroneckerProjSrcEquiv k A).toLinearMap :=
    Module.Basis.ext (indecProjRepBasis k src src) fun p ↦ by
      rw [Subsingleton.elim p Quiver.Path.nil]
      have h1 : (kroneckerARSequence k A).g.app src (indecProjRepBasis k src src Quiver.Path.nil)
          = simpleRepGenerator k src := by
        rw [kroneckerARSequence_g]
        exact indecProjRepToSimpleRep_app_nil k src
      exact ((congrArg (⇑(simpleRepSelfEquiv k src)) h1).trans
        (simpleRepSelfEquiv_apply_generator k src)).trans
        (kroneckerProjSrcEquiv_basis Quiver.Path.nil).symm
  exact LinearMap.congr_fun h y

/-- **The inclusion `S₂ ↪ P₁` is a monomorphism**: it is injective at the target, and the vertex
space of `S₂` at the source is zero. -/
instance mono_kroneckerARSequence_f : Mono (kroneckerARSequence k A).f := by
  constructor
  intro W u v huv
  refine kroneckerRep_hom_ext ((isZero_simpleRep_obj src_ne_tgt).eq_of_tgt _ _) ?_
  have h : u.app tgt ≫ (kroneckerARSequence k A).f.app tgt
      = v.app tgt ≫ (kroneckerARSequence k A).f.app tgt :=
    (NatTrans.comp_app u _ tgt).symm.trans
      ((congrArg (fun e : W ⟶ (kroneckerARSequence k A).X₂ ↦ e.app tgt) huv).trans
        (NatTrans.comp_app v _ tgt))
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine (simpleRepSelfEquiv k tgt).injective ((kroneckerProjTgtEquiv k A).symm.injective ?_)
  -- `h` at `x` compares two composites, whose values at `x` are by definition the values of the
  -- inclusion at `u.app tgt x` and at `v.app tgt x`
  exact (kroneckerSimpleTgtToIndecProjRep_app_tgt_apply _).symm.trans
    ((ConcreteCategory.congr_hom h x).trans (kroneckerSimpleTgtToIndecProjRep_app_tgt_apply _))

/-- **The projection `P₁ ↠ S₁` is an epimorphism.** -/
instance epi_kroneckerARSequence_g : Epi (kroneckerARSequence k A).g := by
  rw [kroneckerARSequence_g]
  exact epi_indecProjRepToSimpleRep k src

variable (k A) in
/-- **The sequence `0 ⟶ S₂ ⟶ P₁ ⟶ S₁ ⟶ 0` of the `A₂` quiver is short exact.** Exactness is checked
vertex by vertex: at the source the first term vanishes and the projection is injective, and at the
target the last term vanishes and the inclusion is surjective. -/
theorem shortExact_kroneckerARSequence : (kroneckerARSequence k A).ShortExact where
  exact := by
    refine (ShortComplex.exact_iff_evaluation _).mpr fun j ↦ ?_
    cases j with
    | src =>
      refine (ShortComplex.exact_iff_mono _ kroneckerSimpleTgtToIndecProjRep_app_src).mpr ?_
      refine ConcreteCategory.mono_of_injective _ fun y₁ y₂ h ↦
        (kroneckerProjSrcEquiv k A).injective ?_
      exact (simpleRepSelfEquiv_kroneckerARSequence_g_app_src y₁).symm.trans
        ((congrArg (simpleRepSelfEquiv k src) h).trans
          (simpleRepSelfEquiv_kroneckerARSequence_g_app_src y₂))
    | tgt =>
      refine (ShortComplex.exact_iff_epi _
        ((isZero_simpleRep_obj src_ne_tgt.symm).eq_of_tgt _ _)).mpr ?_
      refine ConcreteCategory.epi_of_surjective _ fun y ↦
        ⟨(simpleRepSelfEquiv k tgt).symm (kroneckerProjTgtEquiv k A y), ?_⟩
      refine (kroneckerSimpleTgtToIndecProjRep_app_tgt_apply _).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      exact LinearEquiv.symm_apply_apply _ _

end TauCeti
