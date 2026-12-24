/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CanonicalSubmonoid.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Antipode
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.BaseChange
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Regular
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Jacobson
import TauCeti.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.Ring.Compact
import TauCeti.Topology.Algebra.Module.Nakayama

/-!
# The canonical submonoid of a completed group algebra

Let `φ : K →* Γ` be a continuous homomorphism of topological groups, typically the inclusion of a
closed subgroup `H` of a profinite group `G`. Through the induced algebra homomorphism
`completedGroupAlgebra.map R φ`, the completed group algebra `R[[Γ]]` is a left module over
`R[[K]]`. The canonical submonoid `TauCeti.completedGroupAlgebra.canonicalSubmonoid R φ` consists of
the `f ∈ R[[Γ]]` for which `R[[Γ]] ⧸ R[[Γ]] f` is finitely generated over `R[[K]]`.

For a compact `p`-adic Lie group `G`, a closed normal subgroup `H` with `G ⧸ H ≅ ℤ_p` and
`R = ℤ_p`, this is the canonical Ore set `S ⊆ Λ(G)` of Coates–Fukaya–Kato–Sujatha–Venjakob,
relative to `Λ(H)`. Since `R[[K]]` is finite free over `R[[H']]` for an open subgroup `H'` of
`K` (`TauCeti.completedGroupAlgebra.finite_of_isOpen`), the set `S` does not change when `H` is
replaced by an open subgroup (`canonicalSubmonoid_comp_subtype_of_isOpen`): `S` may be computed
relative to any open subgroup of finite index of `H`, for instance a pro-`p` one.

Membership in `S` can be read off from a finite level. Let `J ≤ H` be a pro-`p` subgroup, open in
`H` and normal in `G`, and let `ψ_J : R[[G]] → k[[G ⧸ J]]` pass to `G ⧸ J` and reduce the
coefficients along a surjection `φ : R → k` onto a field of characteristic `p` with closed kernel
in the Jacobson radical, such as `ℤ_p → 𝔽_p`; such a field is finite. Then `f ∈ S` exactly when
`R[[G ⧸ J]] ⧸ R[[G ⧸ J]] φ_J(f)` is finitely generated over `R`, where `φ_J : R[[G]] → R[[G ⧸ J]]`
(`mem_canonicalSubmonoid_iff_module_finite_quotient`), exactly when the cyclic module
`k[[G ⧸ J]] ⧸ k[[G ⧸ J]] ψ_J(f)` is finite (`mem_canonicalSubmonoid_iff_finite_quotient`), and,
when `G ⧸ H ≅ ℤ_p`, exactly when right multiplication by `ψ_J(f)` on `k[[G ⧸ J]]` is injective
(`mem_canonicalSubmonoid_iff_isRightRegular`). These are the equivalences (i) ⇔ (ii) ⇔ (iii) ⇔
(iv) of Lemma 2.1 of Coates–Fukaya–Kato–Sujatha–Venjakob. The finiteness criterion is proved
relative to any compact pro-`p` group `K` mapping onto `J`. Its proof is the topological Nakayama
lemma over `R[[K]]` (`Submodule.eq_top_of_dense_sup_smul_of_le_jacobson`): the radical of `R[[K]]`
contains `a - 1` for `a ∈ K` and the kernel of `φ`, so the kernel of `ψ_J` lies in the closure of
the radical times `R[[G]]`.

The right canonical submonoid `TauCeti.completedGroupAlgebra.rightCanonicalSubmonoid R φ` consists
of the `f` for which the cyclic right module `R[[Γ]] ⧸ f R[[Γ]]` is finitely generated over
`R[[K]]`. The antipode `R[[Γ]] ≃ R[[Γ]]ᵐᵒᵖ` induced by inversion exchanges it with the canonical
submonoid (`mem_rightCanonicalSubmonoid_iff_unop_antipode_mem`), so the criteria above have
right-handed forms: `f` is right canonical relative to `H` exactly when
`R[[G ⧸ J]] ⧸ φ_J(f) R[[G ⧸ J]]` is finitely generated over `R`, exactly when
`k[[G ⧸ J]] ⧸ ψ_J(f) k[[G ⧸ J]]` is finite. When `G ⧸ H ≅ ℤ_p`, left and right regularity agree
in `k[[G ⧸ J]]`, so the right canonical submonoid is the canonical submonoid
(`rightCanonicalSubmonoid_eq_canonicalSubmonoid`) and `f` is canonical exactly when left
multiplication by `ψ_J(f)` on `k[[G ⧸ J]]` is injective
(`mem_canonicalSubmonoid_iff_isLeftRegular`). This is Lemma 2.2 of
Coates–Fukaya–Kato–Sujatha–Venjakob.

## Main definitions

* `TauCeti.completedGroupAlgebra.canonicalSubmonoid R φ hφ`: the canonical submonoid of `R[[Γ]]`
  relative to `R[[K]]`.
* `TauCeti.completedGroupAlgebra.rightCanonicalSubmonoid R φ hφ`: the right canonical submonoid,
  defined with cyclic right modules.

## Main results

* `TauCeti.completedGroupAlgebra.mem_canonicalSubmonoid`: the defining finiteness condition.
* `TauCeti.completedGroupAlgebra.canonicalSubmonoid_comp_subtype_of_isOpen`: replacing `K` by an
  open subgroup of finite index does not change the canonical submonoid.
* `TauCeti.completedGroupAlgebra.canonicalSubmonoid_subtype_eq_top_of_isOpen`: relative to an open
  subgroup of finite index of `Γ`, every element is canonical.
* `TauCeti.completedGroupAlgebra.mapRingHom_mem_canonicalSubmonoid`: reducing the coefficients
  along a surjection with closed kernel preserves elements with cyclic quotient finite over the
  coefficients.
* `TauCeti.completedGroupAlgebra.mem_canonicalSubmonoid_iff_finite_quotient_of_isProP`: relative
  to a compact pro-`p` group mapping onto `J`, `f` is canonical exactly when
  `k[[G ⧸ J]] ⧸ k[[G ⧸ J]] ψ_J(f)` is finite.
* `TauCeti.completedGroupAlgebra.mem_canonicalSubmonoid_iff_module_finite_quotient`,
  `TauCeti.completedGroupAlgebra.mem_canonicalSubmonoid_iff_finite_quotient`,
  `TauCeti.completedGroupAlgebra.mem_canonicalSubmonoid_iff_isRightRegular`: the criteria of
  CFKSV's Lemma 2.1 for membership in the canonical submonoid relative to `H`.
* `TauCeti.completedGroupAlgebra.mem_rightCanonicalSubmonoid`: the defining finiteness condition for
  right modules.
* `TauCeti.completedGroupAlgebra.mem_rightCanonicalSubmonoid_iff_unop_antipode_mem`: the antipode
  exchanges the right and left canonical submonoids.
* `TauCeti.completedGroupAlgebra.mem_rightCanonicalSubmonoid_iff_module_finite_quotient`,
  `TauCeti.completedGroupAlgebra.mem_rightCanonicalSubmonoid_iff_finite_quotient`: the
  right-handed finiteness criteria.
* `TauCeti.completedGroupAlgebra.rightCanonicalSubmonoid_eq_canonicalSubmonoid`,
  `TauCeti.completedGroupAlgebra.mem_canonicalSubmonoid_iff_isLeftRegular`: CFKSV's Lemma 2.2,
  the canonical submonoid is the same when defined with right modules, and the left-regularity
  criterion.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The `GL₂` main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2, Lemmas 2.1–2.2.
-/

public section

namespace TauCeti.completedGroupAlgebra

universe u v w

variable (R : Type u) [CommRing R] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {K : Type w} [Group K] [TopologicalSpace K]

/-- The **canonical submonoid** of the completed group algebra `R[[Γ]]` relative to a continuous
homomorphism `φ : K →* Γ`: the `f` such that `R[[Γ]] ⧸ R[[Γ]] f` is a finitely generated
`R[[K]]`-module, `R[[K]]` acting through `map R φ`. For the inclusion of a closed normal subgroup
`H` of a compact `p`-adic Lie group `G` with `G ⧸ H ≅ ℤ_p`, this is the canonical Ore set of
`Λ(G)`. -/
noncomputable def canonicalSubmonoid (φ : K →* Γ) (hφ : Continuous φ) :
    Submonoid (completedGroupAlgebra R Γ) :=
  letI := (map R φ hφ).toRingHom.toModule
  haveI : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom
  TauCeti.canonicalSubmonoid (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)

variable {R}

/-- An element `f` is canonical relative to `φ` exactly when `R[[Γ]] ⧸ R[[Γ]] f` is finite over
`R[[K]]`, acting through `map R φ`. -/
theorem mem_canonicalSubmonoid {φ : K →* Γ} {hφ : Continuous φ} {f : completedGroupAlgebra R Γ} :
    letI := (map R φ hφ).toRingHom.toModule
    haveI : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)
        (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom
    f ∈ canonicalSubmonoid R φ hφ ↔ Module.Finite (completedGroupAlgebra R K)
      (completedGroupAlgebra R Γ ⧸ Submodule.span (completedGroupAlgebra R Γ) {f}) :=
  letI := (map R φ hφ).toRingHom.toModule
  haveI : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom
  TauCeti.mem_canonicalSubmonoid

/-- Units of `R[[Γ]]`, for instance group elements, are canonical. -/
theorem mem_canonicalSubmonoid_of_isUnit {φ : K →* Γ} {hφ : Continuous φ}
    {u : completedGroupAlgebra R Γ} (hu : IsUnit u) : u ∈ canonicalSubmonoid R φ hφ :=
  letI := (map R φ hφ).toRingHom.toModule
  haveI : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom
  TauCeti.mem_canonicalSubmonoid_of_isUnit hu

variable (R)

/-- **Passing to an open subgroup.** For an open subgroup `H` of finite index of `K`, an element
of `R[[Γ]]` is canonical relative to `φ` exactly when it is canonical relative to the restriction
of `φ` to `H`: `R[[K]]` is a finite `R[[H]]`-module. -/
theorem canonicalSubmonoid_comp_subtype_of_isOpen [SeparatelyContinuousMul K] (φ : K →* Γ)
    (hφ : Continuous φ) {H : Subgroup K} (hH : IsOpen (H : Set K)) [H.FiniteIndex] :
    canonicalSubmonoid R (φ.comp H.subtype) (hφ.comp continuous_subtypeVal) =
      canonicalSubmonoid R φ hφ := by
  let _ := (map R φ hφ).toRingHom.toModule
  let _ := (map R H.subtype continuous_subtypeVal).toRingHom.toModule
  let _ := (map R (φ.comp H.subtype) (hφ.comp continuous_subtypeVal)).toRingHom.toModule
  have : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom
  have : IsScalarTower (completedGroupAlgebra R H) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower
        (map R (φ.comp H.subtype) (hφ.comp continuous_subtypeVal)).toRingHom
  have : IsScalarTower (completedGroupAlgebra R H) (completedGroupAlgebra R K)
      (completedGroupAlgebra R Γ) := ⟨fun c b a ↦ by
    simp only [RingHom.toModule_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      mul_assoc]
    rw [map_comp R H.subtype continuous_subtypeVal φ hφ, AlgHom.comp_apply]⟩
  have := finite_of_isOpen R hH
  exact TauCeti.canonicalSubmonoid_eq_of_finite (completedGroupAlgebra R H)

/-- Relative to an open subgroup `H` of finite index of `Γ`, every element of `R[[Γ]]` is
canonical: `R[[Γ]]` itself is finite over `R[[H]]`. -/
theorem canonicalSubmonoid_subtype_eq_top_of_isOpen [SeparatelyContinuousMul Γ] {H : Subgroup Γ}
    (hH : IsOpen (H : Set Γ)) [H.FiniteIndex] :
    canonicalSubmonoid R H.subtype continuous_subtypeVal = ⊤ :=
  let _ := (map R H.subtype continuous_subtypeVal).toRingHom.toModule
  have : IsScalarTower (completedGroupAlgebra R H) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower
        (map R H.subtype continuous_subtypeVal).toRingHom
  TauCeti.canonicalSubmonoid_eq_top_iff.mpr (finite_of_isOpen R hH)

section Right

/-! ### The right canonical submonoid

Through `(map R φ hφ).op`, the opposite ring `R[[Γ]]ᵐᵒᵖ` is a left module over `R[[K]]ᵐᵒᵖ`, that is
`R[[Γ]]` is a right module over `R[[K]]`. The right canonical submonoid consists of the `f` for
which the cyclic right module `R[[Γ]] ⧸ f R[[Γ]]` is finitely generated over `R[[K]]`; in terms of
opposite rings, `op f` is canonical in `R[[Γ]]ᵐᵒᵖ` relative to `R[[K]]ᵐᵒᵖ`. The antipode
exchanges it with the canonical submonoid. -/

/-- The **right canonical submonoid** of `R[[Γ]]` relative to a continuous homomorphism
`φ : K →* Γ`: the `f` such that the cyclic right module `R[[Γ]] ⧸ f R[[Γ]]` is finitely generated
as a right `R[[K]]`-module, `R[[K]]` acting through `map R φ`. In terms of opposite rings, `op f`
lies in the canonical submonoid of `R[[Γ]]ᵐᵒᵖ` relative to `R[[K]]ᵐᵒᵖ`
(`mem_rightCanonicalSubmonoid_iff_op_mem`). For the canonical Ore set of a compact `p`-adic Lie
group it agrees with `canonicalSubmonoid` (`rightCanonicalSubmonoid_eq_canonicalSubmonoid`). -/
noncomputable def rightCanonicalSubmonoid (φ : K →* Γ) (hφ : Continuous φ) :
    Submonoid (completedGroupAlgebra R Γ) :=
  letI := (map R φ hφ).toRingHom.op.toModule
  haveI : IsScalarTower (completedGroupAlgebra R K)ᵐᵒᵖ (completedGroupAlgebra R Γ)ᵐᵒᵖ
      (completedGroupAlgebra R Γ)ᵐᵒᵖ := SMul.comp.isScalarTower (map R φ hφ).toRingHom.op
  (TauCeti.canonicalSubmonoid (completedGroupAlgebra R K)ᵐᵒᵖ
    (completedGroupAlgebra R Γ)ᵐᵒᵖ).unop

variable {R}

/-- An element `f` is right canonical relative to `φ` exactly when `op f` lies in the canonical
submonoid of the opposite ring `R[[Γ]]ᵐᵒᵖ` relative to `R[[K]]ᵐᵒᵖ`, acting through
`(map R φ).op`. -/
theorem mem_rightCanonicalSubmonoid_iff_op_mem {φ : K →* Γ} {hφ : Continuous φ}
    {f : completedGroupAlgebra R Γ} :
    letI := (map R φ hφ).toRingHom.op.toModule
    haveI : IsScalarTower (completedGroupAlgebra R K)ᵐᵒᵖ (completedGroupAlgebra R Γ)ᵐᵒᵖ
        (completedGroupAlgebra R Γ)ᵐᵒᵖ := SMul.comp.isScalarTower (map R φ hφ).toRingHom.op
    f ∈ rightCanonicalSubmonoid R φ hφ ↔ MulOpposite.op f ∈
      TauCeti.canonicalSubmonoid (completedGroupAlgebra R K)ᵐᵒᵖ (completedGroupAlgebra R Γ)ᵐᵒᵖ :=
  Submonoid.mem_unop

/-- An element `f` is right canonical relative to `φ` exactly when the cyclic right module
`R[[Γ]] ⧸ f R[[Γ]]` is finite over `R[[K]]`, acting on the right of `R[[Γ]]` through `map R φ`.
Right modules are modules over the opposite ring, so `R[[K]]ᵐᵒᵖ` acts through `(map R φ).op`. -/
theorem mem_rightCanonicalSubmonoid {φ : K →* Γ} {hφ : Continuous φ}
    {f : completedGroupAlgebra R Γ} :
    letI := (map R φ hφ).toRingHom.op.toModule
    letI := Module.compHom (completedGroupAlgebra R Γ) (map R φ hφ).toRingHom.op
    haveI : IsScalarTower (completedGroupAlgebra R K)ᵐᵒᵖ (completedGroupAlgebra R Γ)ᵐᵒᵖ
        (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom.op
    f ∈ rightCanonicalSubmonoid R φ hφ ↔ Module.Finite (completedGroupAlgebra R K)ᵐᵒᵖ
      (completedGroupAlgebra R Γ ⧸ Submodule.span (completedGroupAlgebra R Γ)ᵐᵒᵖ {f}) := by
  let := (map R φ hφ).toRingHom.op.toModule
  let := Module.compHom (completedGroupAlgebra R Γ) (map R φ hφ).toRingHom.op
  have : IsScalarTower (completedGroupAlgebra R K)ᵐᵒᵖ (completedGroupAlgebra R Γ)ᵐᵒᵖ
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom.op
  have : IsScalarTower (completedGroupAlgebra R K)ᵐᵒᵖ (completedGroupAlgebra R Γ)ᵐᵒᵖ
      (completedGroupAlgebra R Γ)ᵐᵒᵖ := SMul.comp.isScalarTower (map R φ hφ).toRingHom.op
  rw [mem_rightCanonicalSubmonoid_iff_op_mem, TauCeti.mem_canonicalSubmonoid]
  -- `x ↦ op x` identifies `R[[Γ]] ⧸ f R[[Γ]]` with `R[[Γ]]ᵐᵒᵖ ⧸ R[[Γ]]ᵐᵒᵖ (op f)`, compatibly with
  -- the actions of `R[[K]]ᵐᵒᵖ`.
  let e := (AlgEquiv.opOp R (completedGroupAlgebra R Γ)).quotSpanSingletonOpEquiv f
  refine (Module.Finite.equiv_iff (e.toAddEquiv.toLinearEquiv fun c q ↦ ?_)).symm
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    have he (y : completedGroupAlgebra R Γ) :
        e (Submodule.Quotient.mk y) = Submodule.Quotient.mk (MulOpposite.op y) :=
      AlgEquiv.quotSpanSingletonOpEquiv_mk _ _ y
    rw [← Submodule.Quotient.mk_smul, LinearEquiv.coe_toAddEquiv]
    exact (he _).trans <| (Submodule.Quotient.mk_smul _ c (MulOpposite.op x)).trans <|
      congrArg (c • ·) (he x).symm

/-- **The antipode exchanges the right and left canonical submonoids**: `f` is right canonical
relative to `φ` exactly when its antipode is canonical relative to `φ`. -/
theorem mem_rightCanonicalSubmonoid_iff_unop_antipode_mem {φ : K →* Γ} {hφ : Continuous φ}
    {f : completedGroupAlgebra R Γ} :
    f ∈ rightCanonicalSubmonoid R φ hφ ↔ (antipode R Γ f).unop ∈ canonicalSubmonoid R φ hφ := by
  let := (map R φ hφ).toRingHom.toModule
  let := (map R φ hφ).toRingHom.op.toModule
  have : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R Γ)
      (completedGroupAlgebra R Γ) := SMul.comp.isScalarTower (map R φ hφ).toRingHom
  have : IsScalarTower (completedGroupAlgebra R K)ᵐᵒᵖ (completedGroupAlgebra R Γ)ᵐᵒᵖ
      (completedGroupAlgebra R Γ)ᵐᵒᵖ := SMul.comp.isScalarTower (map R φ hφ).toRingHom.op
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · -- Transport along `(antipode R Γ).symm : R[[Γ]]ᵐᵒᵖ ≃ R[[Γ]]`.
    have := RingHom.map_mem_canonicalSubmonoid
      ((antipode R Γ).symm : (completedGroupAlgebra R Γ)ᵐᵒᵖ →+* completedGroupAlgebra R Γ)
      (antipode R Γ).symm.surjective (antipode R K).symm (fun b x ↦ ?_)
      (mem_rightCanonicalSubmonoid_iff_op_mem.mp hf)
    · simp only [RingHom.coe_coe, antipode_symm_apply, MulOpposite.unop_op] at this
      exact this
    simp only [RingHom.toModule_smul, RingHom.op_apply_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, antipode_symm_apply, MulOpposite.unop_op, antipode_map]
  · -- Transport along `antipode R Γ : R[[Γ]] ≃ R[[Γ]]ᵐᵒᵖ`.
    have := RingHom.map_mem_canonicalSubmonoid
      ((antipode R Γ) : completedGroupAlgebra R Γ →+* (completedGroupAlgebra R Γ)ᵐᵒᵖ)
      (antipode R Γ).surjective (antipode R K) (fun b x ↦ ?_) hf
    · simp only [RingHom.coe_coe, antipode_unop_antipode] at this
      exact mem_rightCanonicalSubmonoid_iff_op_mem.mpr this
    simp only [RingHom.toModule_smul, RingHom.op_apply_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, antipode_map]

end Right

section MembershipCriteria

/-! ### The membership criteria

Let `J` be a normal subgroup of `G` and `ψ : R[[G]] → k[[G ⧸ J]]` the map that passes to
`G ⧸ J` and reduces the coefficients along `φ : R → k`. When a compact pro-`p` group `K` maps
onto `J`, an element `f` of `R[[G]]` is canonical relative to `K` exactly when the cyclic module
`k[[G ⧸ J]] ⧸ k[[G ⧸ J]] ψ(f)` is finite. One direction is a computation: `R[[K]]` acts on that
module through the augmentation followed by `φ`. The other is the topological Nakayama lemma
for the Jacobson radical of `R[[K]]`, which contains the augmentation ideal and the kernel of
`φ`, together with the fact that these generate, up to closure, the kernel of `ψ`. -/

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {k : Type*} [Field k] {φ : R →+* k}

/-- **Reducing the coefficients preserves canonical elements.** Over a compact Hausdorff
coefficient ring `R`, let `f : R →+* S` be surjective with closed kernel. If `R[[Γ]] ⧸ R[[Γ]] x`
is finitely generated over `R`, then so is `S[[Γ]] ⧸ S[[Γ]] y` over `S`, where `y` is the
reduction of `x`. -/
theorem mapRingHom_mem_canonicalSubmonoid [TopologicalSpace R] [IsTopologicalAddGroup R]
    [CompactSpace R] [T2Space R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)] {S : Type*} [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (hker : IsClosed (RingHom.ker f : Set R))
    {x : completedGroupAlgebra R Γ}
    (hx : x ∈ TauCeti.canonicalSubmonoid R (completedGroupAlgebra R Γ)) :
    mapRingHom Γ f x ∈ TauCeti.canonicalSubmonoid S (completedGroupAlgebra S Γ) :=
  (mapRingHom Γ f).map_mem_canonicalSubmonoid (mapRingHom_surjective hf hker) f
    (fun r y ↦ by simp [Algebra.smul_def]) hx

variable [TopologicalSpace R] [CharP k p] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {J : Subgroup G} [J.Normal] {K : Type*} [Group K] [TopologicalSpace K]

omit [TopologicalSpace R] in
/-- The level of `R[[G]]` below a level of `k[[G ⧸ J]]`: for an open normal subgroup `U` of `G`
there is a level `W = U ⊔ J` above `U` such that the kernel of `G ⧸ U → G ⧸ W` is the image of `J`,
and the projection to `R[G ⧸ U]` of an element killed by `ψ` is killed by `R[G ⧸ U] → k[G ⧸ W]`. -/
private theorem exists_le_ker_mapOfLE (U : OpenNormalSubgroup G) :
    ∃ (W : OpenNormalSubgroup G) (hUW : U ≤ W),
      (QuotientGroup.mapOfLE hUW).ker = J.map (QuotientGroup.mk' U.toSubgroup) ∧
      ∀ x : completedGroupAlgebra R G,
        mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk x) = 0 →
          MonoidAlgebra.mapRingHom _ φ
            (MonoidAlgebra.mapDomain (QuotientGroup.mapOfLE hUW) (proj R G U x)) = 0 := by
  -- `V` is the image of `U` in `G ⧸ J`, and `W` its preimage `U ⊔ J` in `G`.
  let V : OpenNormalSubgroup (G ⧸ J) :=
    { toOpenSubgroup := ⟨U.toSubgroup.map (QuotientGroup.mk' J),
        QuotientGroup.isOpenMap_coe _ U.isOpen⟩
      isNormal' := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective J) }
  let W := V.comap (QuotientGroup.mk' J) QuotientGroup.continuous_mk
  have hW : W.toSubgroup = J ⊔ U.toSubgroup :=
    (OpenNormalSubgroup.toSubgroup_comap V _ _).trans (QuotientGroup.comap_map_mk' J U.toSubgroup)
  have hUW : U ≤ W := OpenNormalSubgroup.toSubgroup_le.1 (hW ▸ le_sup_right)
  refine ⟨W, hUW, ?_, fun x hx ↦ ?_⟩
  · rw [QuotientGroup.ker_mapOfLE, hW, Subgroup.map_sup,
      (Subgroup.map_eq_bot_iff _).2 (QuotientGroup.ker_mk' U.toSubgroup).ge, sup_bot_eq]
  -- The level `V` of `ψ x` is the reduction of the level `W` of `x`, pushed injectively along
  -- `G ⧸ W ≃ (G ⧸ J) ⧸ V`.
  rw [mapDomain_mapOfLE_proj hUW]
  have hq : Function.Injective (QuotientGroup.map W.toSubgroup V.toSubgroup
      (QuotientGroup.mk' J) (V.toSubgroup_comap _ QuotientGroup.continuous_mk).le) :=
    (QuotientGroup.map_injective_iff _ _ _ _).2 (V.toSubgroup_comap _ _).ge
  refine MonoidAlgebra.mapDomain_injective hq ?_
  simpa [proj_mapRingHom, proj_map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk V x,
    MonoidAlgebra.mapRingHom_mapDomain] using congrArg (proj k (G ⧸ J) V) hx

/-- **The kernel of `ψ` lies in the closure of the radical of `R[[K]]` times `R[[G]]`.** Let a
compact pro-`p` group `K` map onto the normal subgroup `J` of `G`. An element of `R[[G]]` killed by
the reduction `R[[G]] → k[[G ⧸ J]]` lies in the closure of `rad(R[[K]]) • R[[G]]`. -/
private theorem mem_closure_jacobson_smul_top [IsTopologicalGroup K] [CompactSpace K]
    (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) (hK : IsProP p K) (ι : K →* G) (hι : Continuous ι)
    (hιJ : ι.range = J) {x : completedGroupAlgebra R G}
    (hx : mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk x) = 0) :
    letI := (map R ι hι).toRingHom.toModule
    x ∈ closure ((Ring.jacobson (completedGroupAlgebra R K) •
      ⊤ : Submodule (completedGroupAlgebra R K) (completedGroupAlgebra R G)) : Set _) := by
  let := (map R ι hι).toRingHom.toModule
  set I := Ring.jacobson (completedGroupAlgebra R K)
  -- The radical of `R[[K]]` contains `a - 1` for `a ∈ K` and the scalars in `ker φ`.
  have hker := ker_mapRingHom_comp_proj_le_jacobson (Γ := K) hφ hφJ (U := ⊤)
    (by convert hK.top)
  have hI₁ (a : K) : of R K a - 1 ∈ I := hker <| by
    have ha : (a : K ⧸ (⊤ : OpenNormalSubgroup K).toSubgroup) = ((1 : K) : K ⧸ _) :=
      QuotientGroup.eq.2 (OpenNormalSubgroup.mem_top _)
    simp [RingHom.mem_ker, proj_of, ha, MonoidAlgebra.one_def]
  have hI₂ (r : R) (hr : r ∈ RingHom.ker φ) : algebraMap R (completedGroupAlgebra R K) r ∈ I :=
    hker <| by simpa [RingHom.mem_ker] using hr
  -- At each level `U`, the projection of `x` is that of an element of `I • ⊤`.
  refine mem_closure_of_forall_exists_proj_eq R G fun U ↦ ?_
  let T : AddSubgroup (MonoidAlgebra R (G ⧸ U.toSubgroup)) :=
    (I • ⊤ : Submodule (completedGroupAlgebra R K) (completedGroupAlgebra R G)).toAddSubgroup.map
      (proj R G U).toAddMonoidHom
  suffices proj R G U x ∈ T by
    obtain ⟨y, hy, hyx⟩ := AddSubgroup.mem_map.1 this
    exact ⟨y, hy, hyx⟩
  obtain ⟨W, hUW, hker, hW⟩ := exists_le_ker_mapOfLE (φ := φ) (J := J) U
  -- The projection lies in the kernel of `R[G ⧸ U] → k[G ⧸ W]`, which is generated by `n g - g`
  -- for `n` in the image of `J` and by `ker φ`; all of these come from `I • ⊤`.
  have hz : proj R G U x ∈ (RingHom.ker ((MonoidAlgebra.mapRingHom _ φ).comp
      (MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mapOfLE hUW)))).toAddSubgroup :=
    hW x hx
  rw [TauCeti.MonoidAlgebra.ker_mapRingHom_comp_mapDomainRingHom_eq_closure] at hz
  refine (AddSubgroup.closure_le T).2 ?_ hz
  rintro _ (⟨n, hn, g, c, rfl⟩ | ⟨r, hr, g, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := hker ▸ hn
    obtain ⟨a, rfl⟩ : j ∈ ι.range := hιJ ▸ hj
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    refine AddSubgroup.mem_map.2 ⟨(of R K a - 1) • (algebraMap R _ c * of R G g),
      Submodule.smul_mem_smul (hI₁ a) Submodule.mem_top, ?_⟩
    simp [RingHom.toModule_smul, sub_mul, ← mul_assoc]
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    refine AddSubgroup.mem_map.2 ⟨algebraMap R (completedGroupAlgebra R K) r • of R G g,
      Submodule.smul_mem_smul (hI₂ r hr) Submodule.mem_top, ?_⟩
    simp [RingHom.toModule_smul]

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [CompactSpace G]

/-- **Passing to `G ⧸ J` preserves canonical elements.** If a group `K` maps into the normal
subgroup `J` of `G` and `R[[G]] ⧸ R[[G]] f` is finitely generated over `R[[K]]`, then
`R[[G ⧸ J]] ⧸ R[[G ⧸ J]] φ_J(f)` is finitely generated over `R`: `R[[K]]` acts on it through the
augmentation. -/
private theorem _root_.MonoidHom.map_mem_canonicalSubmonoid_of_mem (ι : K →* G)
    (hι : Continuous ι) (hιJ : ι.range ≤ J) {f : completedGroupAlgebra R G}
    (hf : f ∈ canonicalSubmonoid R ι hι) :
    map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f ∈
      TauCeti.canonicalSubmonoid R (completedGroupAlgebra R (G ⧸ J)) := by
  let := (map R ι hι).toRingHom.toModule
  have : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R G)
      (completedGroupAlgebra R G) := SMul.comp.isScalarTower (map R ι hι).toRingHom
  refine RingHom.map_mem_canonicalSubmonoid
    (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk).toRingHom
    (map_surjective R _ QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective J))
    (augmentation R K) (fun a x ↦ ?_) hf
  have h1 (b : K) : (QuotientGroup.mk' J).comp ι b = 1 := by
    simpa using hιJ ⟨b, rfl⟩
  have h2 : map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk (map R ι hι a) =
      algebraMap R _ (augmentation R K a) := by
    rw [← AlgHom.comp_apply, ← map_comp R ι hι (QuotientGroup.mk' J) QuotientGroup.continuous_mk]
    exact map_apply_of_forall_eq_one R _ _ h1 a
  simp only [RingHom.toModule_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, h2,
    Algebra.smul_def]

variable [TotallyDisconnectedSpace R] [IsTopologicalGroup K] [CompactSpace K]

/-- The substantial half of `mem_canonicalSubmonoid_iff_finite_quotient_of_isProP`: lifts of the
elements of `k[[G ⧸ J]] ⧸ k[[G ⧸ J]] ψ(f)`, together with `R[[G]] f`, generate `R[[G]]` over
`R[[K]]` up to the closure of `rad(R[[K]]) • R[[G]]`, which the topological Nakayama lemma
removes. -/
private theorem mem_canonicalSubmonoid_of_finite_quotient (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) (hφc : IsClosed (RingHom.ker φ : Set R))
    (hK : IsProP p K) (ι : K →* G) (hι : Continuous ι) (hιJ : ι.range = J)
    {f : completedGroupAlgebra R G} (hf : Finite (completedGroupAlgebra k (G ⧸ J) ⧸
      Submodule.span (completedGroupAlgebra k (G ⧸ J))
        {mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)})) :
    f ∈ canonicalSubmonoid R ι hι := by
  let := (map R ι hι).toRingHom.toModule
  have : IsScalarTower (completedGroupAlgebra R K) (completedGroupAlgebra R G)
      (completedGroupAlgebra R G) := SMul.comp.isScalarTower (map R ι hι).toRingHom
  let ψ : completedGroupAlgebra R G →+* completedGroupAlgebra k (G ⧸ J) :=
    (mapRingHom (G ⧸ J) φ).comp (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk).toRingHom
  have hψ : Function.Surjective ψ := (mapRingHom_surjective hφ hφc).comp
    (map_surjective R _ QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective J))
  set X := completedGroupAlgebra k (G ⧸ J) ⧸
    Submodule.span (completedGroupAlgebra k (G ⧸ J)) {ψ f}
  choose lift hlift using fun ξ : X ↦ ((Submodule.Quotient.mk_surjective _).comp hψ) ξ
  set I := Ring.jacobson (completedGroupAlgebra R K)
  set N := Submodule.span (completedGroupAlgebra R K) (Set.range lift) ⊔
    (Submodule.span (completedGroupAlgebra R G) {f}).restrictScalars (completedGroupAlgebra R K)
  -- `R[[G]]` is a compact module over `R[[K]]`, and `N` is compact, hence closed.
  have : ContinuousSMul (completedGroupAlgebra R K) (completedGroupAlgebra R G) :=
    ⟨by
      simp only [RingHom.toModule_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (continuous_map R ι hι).fst'.mul continuous_snd⟩
  have := IsCompactModule.isLinearTopology (R := completedGroupAlgebra R K)
    (M := completedGroupAlgebra R G) ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hNc : IsClosed (N : Set (completedGroupAlgebra R G)) := by
    rw [Submodule.coe_sup, Submodule.coe_restrictScalars]
    exact ((Submodule.fg_span (Set.finite_range lift)).isCompact.add
      (Submodule.fg_span_singleton f).isCompact).isClosed
  -- Every `x` is `lift (ψ x mod ψ f) + w f` plus an element of the closure of `I • ⊤`.
  have hNd : Dense ((N ⊔ I • ⊤ : Submodule (completedGroupAlgebra R K)
      (completedGroupAlgebra R G)) : Set (completedGroupAlgebra R G)) := by
    intro x
    obtain ⟨w', hw'⟩ := Submodule.mem_span_singleton.1
      ((Submodule.Quotient.eq _).1 (hlift (Submodule.Quotient.mk (ψ x))).symm)
    obtain ⟨w, rfl⟩ := hψ w'
    set z := x - lift (Submodule.Quotient.mk (ψ x)) - w * f
    have hz : z ∈ closure ((I • ⊤ : Submodule (completedGroupAlgebra R K)
        (completedGroupAlgebra R G)) : Set _) := by
      refine mem_closure_jacobson_smul_top hφ hφJ hK ι hι hιJ ?_
      -- The hypothesis of `mem_closure_jacobson_smul_top` is `ψ z = 0`, by definition of `ψ`.
      change ψ z = 0
      rw [map_sub, map_sub, map_mul, ← smul_eq_mul, hw', sub_self]
    have hmem : lift (Submodule.Quotient.mk (ψ x)) + w * f ∈ N :=
      N.add_mem (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self f)))
    have hx : x = (lift (Submodule.Quotient.mk (ψ x)) + w * f) + z := by
      simp only [z]; abel
    have hcl : x ∈ (N ⊔ I • ⊤).toAddSubgroup.topologicalClosure := by
      rw [hx]
      refine AddSubgroup.add_mem _ (AddSubgroup.le_topologicalClosure _
        (Submodule.mem_sup_left hmem)) ?_
      rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
      exact closure_mono (SetLike.coe_subset_coe.2 le_sup_right) hz
    simpa [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe] using hcl
  -- By Nakayama `N` is everything, so the images of the lifts span `R[[G]] ⧸ R[[G]] f`.
  exact TauCeti.mem_canonicalSubmonoid_of_span_sup_eq_top (Set.finite_range lift)
    (Submodule.eq_top_of_dense_sup_smul_of_le_jacobson le_rfl hNc hNd)

/-- **Membership in the canonical submonoid, relative to a pro-`p` group.** Let a compact pro-`p`
group `K` map onto the normal subgroup `J` of the compact group `G`, and let `φ : R → k` be a
surjection onto a field of characteristic `p` with closed kernel contained in the Jacobson radical
of the compact coefficient ring `R`, such as the residue map `ℤ_p → 𝔽_p`. An element `f`
of `R[[G]]` is canonical relative to `K`, that is, `R[[G]] ⧸ R[[G]] f` is finitely generated over
`R[[K]]`, exactly when `k[[G ⧸ J]] ⧸ k[[G ⧸ J]] ψ(f)` is finite, where `ψ : R[[G]] → k[[G ⧸ J]]`
passes to `G ⧸ J` and reduces the coefficients along `φ`. -/
theorem mem_canonicalSubmonoid_iff_finite_quotient_of_isProP (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R)
    (hφc : IsClosed (RingHom.ker φ : Set R)) (hK : IsProP p K) (ι : K →* G) (hι : Continuous ι)
    (hιJ : ι.range = J) (f : completedGroupAlgebra R G) :
    f ∈ canonicalSubmonoid R ι hι ↔ Finite (completedGroupAlgebra k (G ⧸ J) ⧸
      Submodule.span (completedGroupAlgebra k (G ⧸ J))
        {mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)}) :=
  ⟨fun hf ↦ by
    have := mapRingHom_mem_canonicalSubmonoid hφ hφc
      (ι.map_mem_canonicalSubmonoid_of_mem hι hιJ.le hf)
    rw [TauCeti.mem_canonicalSubmonoid] at this
    have := φ.finite_codomain_of_surjective_of_isClosed_ker hφ hφc
    exact Module.finite_of_finite k,
    mem_canonicalSubmonoid_of_finite_quotient hφ hφJ hφc hK ι hι hιJ⟩

omit [TopologicalSpace R] [J.Normal] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [TotallyDisconnectedSpace R] in
/-- An open subgroup `J` of a closed subgroup `H` of `G` is compact and computes the canonical
submonoid relative to `H`. -/
private theorem canonicalSubmonoid_subgroupOf {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H)) :
    CompactSpace (J.subgroupOf H) ∧ (H.subtype.comp (J.subgroupOf H).subtype).range = J ∧
      canonicalSubmonoid R (H.subtype.comp (J.subgroupOf H).subtype)
        (continuous_subtypeVal.comp continuous_subtypeVal) =
        canonicalSubmonoid R H.subtype continuous_subtypeVal := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have := Subgroup.quotient_finite_of_isOpen _ hJ
  have : (J.subgroupOf H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨isCompact_iff_compactSpace.1 ((J.subgroupOf H).isClosed_of_isOpen hJ).isCompact, ?_,
    canonicalSubmonoid_comp_subtype_of_isOpen R H.subtype continuous_subtypeVal hJ⟩
  ext g
  simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ Subgroup.mem_subgroupOf.1 a.property,
    fun hg ↦ ⟨⟨⟨g, hJH hg⟩, Subgroup.mem_subgroupOf.2 hg⟩, rfl⟩⟩

/-- **Criteria for membership in the canonical submonoid**, (i) ⇔ (iii). Let `H` be a closed
subgroup of the compact group `G` and `J ≤ H` a pro-`p` subgroup, open in `H` and normal in `G`.
With `φ : R → k` as in `mem_canonicalSubmonoid_iff_finite_quotient_of_isProP`, an element `f` of
`R[[G]]` is canonical relative to `H`, that is, `R[[G]] ⧸ R[[G]] f` is finitely generated over
`R[[H]]`, exactly when `k[[G ⧸ J]] ⧸ k[[G ⧸ J]] ψ_J(f)` is finite, where
`ψ_J : R[[G]] → k[[G ⧸ J]]`. For `R = ℤ_p` and `k = 𝔽_p` this is the equivalence (i) ⇔ (iii) of
Coates–Fukaya–Kato–Sujatha–Venjakob's Lemma 2.1. -/
theorem mem_canonicalSubmonoid_iff_finite_quotient (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) (hφc : IsClosed (RingHom.ker φ : Set R))
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (hJH : J ≤ H)
    (hJ : IsOpen (J.subgroupOf H : Set H)) (hJp : IsProP p J) (f : completedGroupAlgebra R G) :
    f ∈ canonicalSubmonoid R H.subtype continuous_subtypeVal ↔
      Finite (completedGroupAlgebra k (G ⧸ J) ⧸ Submodule.span (completedGroupAlgebra k (G ⧸ J))
        {mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)}) := by
  obtain ⟨_, hrange, hS⟩ := canonicalSubmonoid_subgroupOf (R := R) hH hJH hJ
  rw [← hS]
  exact mem_canonicalSubmonoid_iff_finite_quotient_of_isProP hφ hφJ hφc
    ((Subgroup.isProP_subgroupOf_iff hJH).2 hJp) _ _ hrange f

variable (φ) in
/-- **Criteria for membership in the canonical submonoid**, (i) ⇔ (ii). In the setting of
`mem_canonicalSubmonoid_iff_finite_quotient`, an element `f` of `R[[G]]` is canonical relative to
`H` exactly when `R[[G ⧸ J]] ⧸ R[[G ⧸ J]] φ_J(f)` is finitely generated over `R`, where
`φ_J : R[[G]] → R[[G ⧸ J]]` is induced by `G → G ⧸ J`. The surjection `φ` onto a field is only
used in the proof. For `R = ℤ_p` this is the equivalence (i) ⇔ (ii) of
Coates–Fukaya–Kato–Sujatha–Venjakob's Lemma 2.1. -/
theorem mem_canonicalSubmonoid_iff_module_finite_quotient (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) (hφc : IsClosed (RingHom.ker φ : Set R))
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (hJH : J ≤ H)
    (hJ : IsOpen (J.subgroupOf H : Set H)) (hJp : IsProP p J) (f : completedGroupAlgebra R G) :
    f ∈ canonicalSubmonoid R H.subtype continuous_subtypeVal ↔
      Module.Finite R (completedGroupAlgebra R (G ⧸ J) ⧸
        Submodule.span (completedGroupAlgebra R (G ⧸ J))
          {map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f}) := by
  rw [← TauCeti.mem_canonicalSubmonoid]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨_, hrange, hS⟩ := canonicalSubmonoid_subgroupOf (R := R) hH hJH hJ
    rw [← hS] at hf
    exact MonoidHom.map_mem_canonicalSubmonoid_of_mem _ _ hrange.le hf
  · have := mapRingHom_mem_canonicalSubmonoid hφ hφc hf
    rw [TauCeti.mem_canonicalSubmonoid] at this
    have := φ.finite_codomain_of_surjective_of_isClosed_ker hφ hφc
    exact (mem_canonicalSubmonoid_iff_finite_quotient hφ hφJ hφc hH hJH hJ hJp f).2
      (Module.finite_of_finite k)

/-- **Criteria for membership in the canonical submonoid**, (i) ⇔ (iv). Let `H` be a normal
subgroup of the profinite group `G` with `G ⧸ H ≅ ℤ_p`, and `J ≤ H` a pro-`p` subgroup, open in
`H` and normal in `G`. With `φ : R → k` as in
`mem_canonicalSubmonoid_iff_finite_quotient_of_isProP`, an element `f` of `R[[G]]` is canonical
relative to `H` exactly when right multiplication by `ψ_J(f)` on `k[[G ⧸ J]]` is injective. For
`R = ℤ_p` and `k = 𝔽_p` this is the equivalence (i) ⇔ (iv) of Coates–Fukaya–Kato–Sujatha–
Venjakob's Lemma 2.1. -/
theorem mem_canonicalSubmonoid_iff_isRightRegular [TotallyDisconnectedSpace G]
    (hφ : Function.Surjective φ) (hφJ : RingHom.ker φ ≤ Ring.jacobson R)
    (hφc : IsClosed (RingHom.ker φ : Set R)) {H : Subgroup G} [H.Normal]
    (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p]) (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H))
    (hJp : IsProP p J) (f : completedGroupAlgebra R G) :
    f ∈ canonicalSubmonoid R H.subtype continuous_subtypeVal ↔
      IsRightRegular
        (mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)) := by
  have : T2Space (G ⧸ H) := e.toHomeomorph.isEmbedding.t2Space
  have hH : IsClosed (H : Set G) := QuotientGroup.t1Space_iff.mp inferInstance
  have := φ.finite_codomain_of_surjective_of_isClosed_ker hφ hφc
  rw [mem_canonicalSubmonoid_iff_finite_quotient hφ hφJ hφc hH hJH hJ hJp,
    isRightRegular_iff_finite_quotient_span_quotient e hJH hJ]

/-! ### The right-handed criteria

The antipode `R[[G]] ≃ R[[G]]ᵐᵒᵖ` commutes with `ψ_J` and exchanges cyclic left and right modules,
so the criteria above transfer to the right canonical submonoid. When `G ⧸ H ≅ ℤ_p`, left and
right regularity agree in `k[[G ⧸ J]]`, and the right canonical submonoid is the canonical
submonoid. -/

omit [Fact p.Prime] [CharP k p] [IsTopologicalGroup G] [CompactSpace G] in
/-- Passing to `G ⧸ J` commutes with the antipode. -/
private theorem map_mk_unop_antipode {S : Type*} [CommRing S] (f : completedGroupAlgebra S G) :
    map S (QuotientGroup.mk' J) QuotientGroup.continuous_mk (antipode S G f).unop =
      (antipode S (G ⧸ J) (map S (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)).unop :=
  -- `rw [antipode_map]` fails here: the motive mentions `QuotientGroup.continuous_mk`, whose type
  -- matches `Continuous (QuotientGroup.mk' J)` only up to unfolding. `unop (op x)` is `x`.
  (congrArg MulOpposite.unop
    (antipode_map (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)).symm

omit [Fact p.Prime] [TopologicalSpace R] [CharP k p] [IsTopologicalGroup G] [IsTopologicalRing R]
  [CompactSpace R] [T2Space R] [CompactSpace G] [TotallyDisconnectedSpace R] in
/-- Passing to `G ⧸ J` and reducing the coefficients commutes with the antipode. -/
private theorem mapRingHom_map_unop_antipode (f : completedGroupAlgebra R G) :
    mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk
      (antipode R G f).unop) =
      (antipode k (G ⧸ J) (mapRingHom (G ⧸ J) φ
        (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f))).unop := by
  rw [map_mk_unop_antipode, antipode_mapRingHom, MulOpposite.unop_op]

/-- **Criteria for membership in the right canonical submonoid**, finiteness at level `J`. In the
setting of `mem_canonicalSubmonoid_iff_finite_quotient`, `R[[G]] ⧸ f R[[G]]` is finitely generated
as a right `R[[H]]`-module exactly when the cyclic right module `k[[G ⧸ J]] ⧸ ψ_J(f) k[[G ⧸ J]]` is
finite. For `R = ℤ_p` and `k = 𝔽_p` this is the corresponding right-handed criterion of
Coates–Fukaya–Kato–Sujatha–Venjakob's Lemma 2.2. -/
theorem mem_rightCanonicalSubmonoid_iff_finite_quotient (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) (hφc : IsClosed (RingHom.ker φ : Set R))
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (hJH : J ≤ H)
    (hJ : IsOpen (J.subgroupOf H : Set H)) (hJp : IsProP p J) (f : completedGroupAlgebra R G) :
    f ∈ rightCanonicalSubmonoid R H.subtype continuous_subtypeVal ↔
      Finite (completedGroupAlgebra k (G ⧸ J) ⧸
        Submodule.span (completedGroupAlgebra k (G ⧸ J))ᵐᵒᵖ
          {mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)}) := by
  refine mem_rightCanonicalSubmonoid_iff_unop_antipode_mem.trans ?_
  rw [mem_canonicalSubmonoid_iff_finite_quotient hφ hφJ hφc hH hJH hJ hJp,
    mapRingHom_map_unop_antipode]
  exact ((antipode k (G ⧸ J)).quotSpanSingletonOpEquiv _).toEquiv.finite_iff.symm

variable (φ) in
/-- **Criteria for membership in the right canonical submonoid**, finiteness over `R`. In the
setting of `mem_canonicalSubmonoid_iff_finite_quotient`, `R[[G]] ⧸ f R[[G]]` is finitely generated
as a right `R[[H]]`-module exactly when `R[[G ⧸ J]] ⧸ φ_J(f) R[[G ⧸ J]]` is finitely generated
over `R`. The surjection `φ` onto a field is only used in the proof. For `R = ℤ_p` this is the
corresponding right-handed criterion of Coates–Fukaya–Kato–Sujatha–Venjakob's Lemma 2.2. -/
theorem mem_rightCanonicalSubmonoid_iff_module_finite_quotient (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) (hφc : IsClosed (RingHom.ker φ : Set R))
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (hJH : J ≤ H)
    (hJ : IsOpen (J.subgroupOf H : Set H)) (hJp : IsProP p J) (f : completedGroupAlgebra R G) :
    f ∈ rightCanonicalSubmonoid R H.subtype continuous_subtypeVal ↔
      Module.Finite R (completedGroupAlgebra R (G ⧸ J) ⧸
        Submodule.span (completedGroupAlgebra R (G ⧸ J))ᵐᵒᵖ
          {map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f}) := by
  refine mem_rightCanonicalSubmonoid_iff_unop_antipode_mem.trans ?_
  rw [mem_canonicalSubmonoid_iff_module_finite_quotient φ hφ hφJ hφc hH hJH hJ hJp,
    map_mk_unop_antipode]
  exact (Module.Finite.equiv_iff ((antipode R (G ⧸ J)).quotSpanSingletonOpEquiv _)).symm

/-- **The canonical submonoid is two-sided.** Let `H` be a normal subgroup of the profinite group
`G` with `G ⧸ H ≅ ℤ_p`, and `J ≤ H` a pro-`p` subgroup, open in `H` and normal in `G`. With
`φ : R → k` as in `mem_canonicalSubmonoid_iff_finite_quotient_of_isProP`, `R[[G]] ⧸ f R[[G]]` is
finitely generated as a right `R[[H]]`-module exactly when `R[[G]] ⧸ R[[G]] f` is finitely
generated as a left `R[[H]]`-module. For `R = ℤ_p` this is the statement of
Coates–Fukaya–Kato–Sujatha–Venjakob's Lemma 2.2 that the canonical Ore set `S` is the same whether
defined with left or with right modules. -/
theorem rightCanonicalSubmonoid_eq_canonicalSubmonoid [TotallyDisconnectedSpace G]
    (hφ : Function.Surjective φ) (hφJ : RingHom.ker φ ≤ Ring.jacobson R)
    (hφc : IsClosed (RingHom.ker φ : Set R)) {H : Subgroup G} [H.Normal]
    (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p]) (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H))
    (hJp : IsProP p J) :
    rightCanonicalSubmonoid R H.subtype continuous_subtypeVal =
      canonicalSubmonoid R H.subtype continuous_subtypeVal := by
  have : T2Space (G ⧸ H) := e.toHomeomorph.isEmbedding.t2Space
  have hH : IsClosed (H : Set G) := QuotientGroup.t1Space_iff.mp inferInstance
  have := φ.finite_codomain_of_surjective_of_isClosed_ker hφ hφc
  ext f
  rw [mem_rightCanonicalSubmonoid_iff_finite_quotient hφ hφJ hφc hH hJH hJ hJp,
    ← isLeftRegular_iff_finite_quotient_span_op_quotient e hJH hJ,
    isLeftRegular_iff_isRightRegular_quotient (O := k) (by simp) e hJH hJ,
    mem_canonicalSubmonoid_iff_isRightRegular hφ hφJ hφc e hJH hJ hJp]

/-- **Criteria for membership in the canonical submonoid**, left regularity. In the setting of
`mem_canonicalSubmonoid_iff_isRightRegular`, an element `f` of `R[[G]]` is canonical relative to
`H` exactly when left multiplication by `ψ_J(f)` on `k[[G ⧸ J]]` is injective. For `R = ℤ_p` and
`k = 𝔽_p` this is the last criterion of Coates–Fukaya–Kato–Sujatha–Venjakob's Lemma 2.2. -/
theorem mem_canonicalSubmonoid_iff_isLeftRegular [TotallyDisconnectedSpace G]
    (hφ : Function.Surjective φ) (hφJ : RingHom.ker φ ≤ Ring.jacobson R)
    (hφc : IsClosed (RingHom.ker φ : Set R)) {H : Subgroup G} [H.Normal]
    (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p]) (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H))
    (hJp : IsProP p J) (f : completedGroupAlgebra R G) :
    f ∈ canonicalSubmonoid R H.subtype continuous_subtypeVal ↔
      IsLeftRegular
        (mapRingHom (G ⧸ J) φ (map R (QuotientGroup.mk' J) QuotientGroup.continuous_mk f)) := by
  rw [mem_canonicalSubmonoid_iff_isRightRegular hφ hφJ hφc e hJH hJ hJp,
    isLeftRegular_iff_isRightRegular_quotient (O := k) (by simp) e hJH hJ]

end MembershipCriteria

end TauCeti.completedGroupAlgebra
