/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RepresentationTheory.Rep.TensorShortExact

public import TauCeti.RepresentationTheory.Induction.TrivialSubgroup

/-!
# The dimension-shifting sequences

For a representation `A` of a group `G`, the embedding `A ⟶ Coind_⊥^G A` into the representation
coinduced from the trivial subgroup and the projection `Ind_⊥^G A ⟶ A` from the induced
representation give short exact sequences

`0 ⟶ A ⟶ Coind_⊥^G A ⟶ dimensionShiftUp A ⟶ 0` and
`0 ⟶ dimensionShiftDown A ⟶ Ind_⊥^G A ⟶ A ⟶ 0`,

which stay short exact after restriction along any monoid homomorphism `H →* G`. As
representations of `G` itself, the middle terms have vanishing positive-degree cohomology
(`groupCohomology.isZero_coindBot_succ`), respectively homology
(`groupHomology.isZero_indBot_succ`), and for a finite group vanishing Tate cohomology in every
degree (`TauCeti.TateCohomology.isZero_coindBot`, `TauCeti.TateCohomology.isZero_indBot`), so the
connecting homomorphisms of these sequences shift degrees. This is the *dimension shifting* of
Milne, *Class Field Theory*, II 1.13 and 1.28; this file provides the sequences themselves.

The constructions follow `ClassFieldTheory/Cohomology/Functors/UpDown.lean` in
`kbuzzard/ClassFieldTheory`, commit `ccc3323c6750abca25b49b35106f54eb3a398509`.

## Main definitions

* `Rep.dimensionShiftUp`, `Rep.dimensionShiftUpπ`, `Rep.dimensionShiftUpSES`: the cokernel of
  `A ⟶ Coind_⊥^G A` and its short complex.
* `Rep.dimensionShiftDown`, `Rep.dimensionShiftDownι`, `Rep.dimensionShiftDownSES`: the kernel of
  `Ind_⊥^G A ⟶ A` and its short complex.
* `Rep.dimensionShiftUpπIsCokernel`, `Rep.dimensionShiftDownιIsKernel`: their universal
  properties. The shifts and their maps are opaque, so consumers construct maps through these
  properties; the two short complexes are exposed as `ShortComplex.mk` of these maps.
* `Rep.dimensionShiftUpMap`, `Rep.dimensionShiftDownMap`: the maps a morphism of coefficients
  induces on the two shifts, and `Rep.dimensionShiftUpSESMap`, `Rep.dimensionShiftDownSESMap`: the
  morphisms it induces between the short complexes.
* `CategoryTheory.ShortComplex.Exact.fromDimensionShiftDownSES`: the morphism from the downward
  sequence of `M` to a short exact sequence `S` attached to a morphism `m : M ⟶ S.X₃` and a
  `k`-linear lift of `m` to `S.X₂`.

## Main statements

* `Rep.dimensionShiftUpSES_def`, `Rep.dimensionShiftDownSES_def`: the maps in the two short
  complexes.
* `Rep.dimensionShiftUpSES_shortExact`, `Rep.dimensionShiftUpSES_res_shortExact`,
  `Rep.dimensionShiftUpSES_tensorLeft_shortExact`: the upward sequence is short exact, also after
  restriction and after tensoring on the left with any representation.
* `Rep.dimensionShiftDownSES_shortExact`, `Rep.dimensionShiftDownSES_res_shortExact`,
  `Rep.dimensionShiftDownSES_tensorLeft_shortExact`: the same for the downward sequence.
* `Rep.dimensionShiftUpπ_naturality`, `Rep.dimensionShiftDownι_naturality`: the coefficient maps
  commute with the quotient projection and with the kernel inclusion.
* `Rep.projective_dimensionShiftUp` (for a finite group), `Rep.projective_dimensionShiftDown`: the
  two shifts preserve projectivity over `k`.
* `CategoryTheory.ShortComplex.ShortExact.exists_dimensionShiftDownSES_hom_τ₃_eq`: if `M` is
  projective over `k`, every morphism `M ⟶ S.X₃` extends to a morphism from the downward sequence
  of `M` to `S`.

## References

* J. S. Milne, *Class Field Theory*, Chapter II, §1.
* K. S. Brown, *Cohomology of Groups*, Chapter III, §7.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-! ### The upward dimension shift -/

/-- The cokernel of the embedding `A ⟶ Coind_⊥^G A`, so that
`Hⁿ⁺¹(G, dimensionShiftUp A) ≅ Hⁿ⁺²(G, A)`. -/
def dimensionShiftUp (A : Rep k G) : Rep k G := cokernel (coindBotUnit A)

/-- The projection from the coinduced module onto `dimensionShiftUp A`. -/
def dimensionShiftUpπ (A : Rep k G) : coindBot k G A.V ⟶ dimensionShiftUp A :=
  cokernel.π (coindBotUnit A)

/-- The projection onto `dimensionShiftUp A` is an epimorphism. -/
instance dimensionShiftUpπ_epi (A : Rep k G) : Epi (dimensionShiftUpπ A) :=
  inferInstanceAs (Epi (cokernel.π (coindBotUnit A)))

/-- The embedding into the coinduced module followed by the dimension-shift projection is zero. -/
@[reassoc (attr := simp)]
theorem coindBotUnit_comp_dimensionShiftUpπ (A : Rep k G) :
    coindBotUnit A ≫ dimensionShiftUpπ A = 0 :=
  cokernel.condition (coindBotUnit A)

/-- The dimension-shift projection is a cokernel of the embedding into the coinduced module. -/
def dimensionShiftUpπIsCokernel (A : Rep k G) :
    IsColimit (CokernelCofork.ofπ (dimensionShiftUpπ A)
      (coindBotUnit_comp_dimensionShiftUpπ A)) :=
  cokernelIsCokernel (coindBotUnit A)

/-- The short complex `A ⟶ Coind_⊥^G A ⟶ dimensionShiftUp A`, the cokernel sequence of
`coindBotUnit A`. -/
@[expose, implicit_reducible, simps X₁ X₂ X₃ f g]
def dimensionShiftUpSES (A : Rep k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A) (coindBotUnit_comp_dimensionShiftUpπ A)

/-- The upward dimension-shifting short complex has maps the embedding into the coinduced module
and the dimension-shift projection. -/
theorem dimensionShiftUpSES_def (A : Rep k G) :
    dimensionShiftUpSES A = ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
      (coindBotUnit_comp_dimensionShiftUpπ A) :=
  (rfl)

/-- The short complex `A ⟶ Coind_⊥^G A ⟶ dimensionShiftUp A` is short exact. -/
theorem dimensionShiftUpSES_shortExact (A : Rep k G) : (dimensionShiftUpSES A).ShortExact :=
  TauCeti.cokernelSequence_shortExact (coindBotUnit A)

/-- The upward dimension-shifting short complex stays short exact after restriction along any
monoid homomorphism `f : H →* G`. -/
theorem dimensionShiftUpSES_res_shortExact (A : Rep k G) {H : Type*} [Monoid H] (f : H →* G) :
    ((dimensionShiftUpSES A).map (resFunctor f)).ShortExact :=
  (shortExact_res f).mpr (dimensionShiftUpSES_shortExact A)

/-- The upward dimension-shifting short complex stays short exact after tensoring on the left with
any representation `M`: the embedding into the coinduced module has the `k`-linear retraction
`f ↦ f 1`. -/
theorem dimensionShiftUpSES_tensorLeft_shortExact (A M : Rep k G) :
    ((dimensionShiftUpSES A).map (tensorLeft M)).ShortExact := by
  have : Epi (dimensionShiftUpSES A).g := (dimensionShiftUpSES_shortExact A).epi_g
  exact shortExact_map_tensorLeft_of_leftInverse (dimensionShiftUpSES_shortExact A).exact M
    (leftInverse_coindBotUnit A)

/-- The upward dimension shift by a finite group preserves projectivity over `k`. -/
instance projective_dimensionShiftUp [Finite G] (M : Rep k G) [Module.Projective k M.V] :
    Module.Projective k (dimensionShiftUp M).V := by
  have hD := dimensionShiftUpSES_shortExact M
  have := hD.epi_g
  obtain ⟨s, hs, -⟩ := hD.exact.rep_exists_rightInverse_of_leftInverse
    (leftInverse_coindBotUnit M)
  have : Module.Projective k (coindBot k G M.V).V := .of_equiv (coindBotEquivPi k G M.V).symm
  exact Module.Projective.of_split (M := (coindBot k G M.V).V) s
    (dimensionShiftUpπ M).hom.toLinearMap (LinearMap.ext hs)

/-! ### The downward dimension shift -/

/-- The kernel of the projection `Ind_⊥^G A ⟶ A`, so that
`Ĥⁿ(G, A) ≅ Ĥⁿ⁺¹(G, dimensionShiftDown A)` when `G` is finite. -/
def dimensionShiftDown (A : Rep k G) : Rep k G := kernel (indBotCounit A)

/-- The inclusion of `dimensionShiftDown A` into the induced module. -/
def dimensionShiftDownι (A : Rep k G) : dimensionShiftDown A ⟶ indBot k G A.V :=
  kernel.ι (indBotCounit A)

/-- The inclusion of `dimensionShiftDown A` is a monomorphism. -/
instance dimensionShiftDownι_mono (A : Rep k G) : Mono (dimensionShiftDownι A) :=
  inferInstanceAs (Mono (kernel.ι (indBotCounit A)))

/-- The dimension-shift inclusion followed by the projection onto `A` is zero. -/
@[reassoc (attr := simp)]
theorem dimensionShiftDownι_comp_indBotCounit (A : Rep k G) :
    dimensionShiftDownι A ≫ indBotCounit A = 0 :=
  kernel.condition (indBotCounit A)

/-- The dimension-shift inclusion is a kernel of the projection onto `A`. -/
def dimensionShiftDownιIsKernel (A : Rep k G) :
    IsLimit (KernelFork.ofι (dimensionShiftDownι A)
      (dimensionShiftDownι_comp_indBotCounit A)) :=
  kernelIsKernel (indBotCounit A)

/-- The short complex `dimensionShiftDown A ⟶ Ind_⊥^G A ⟶ A`, the kernel sequence of
`indBotCounit A`. -/
@[expose, implicit_reducible, simps X₁ X₂ X₃ f g]
def dimensionShiftDownSES (A : Rep k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (dimensionShiftDownι A) (indBotCounit A) (dimensionShiftDownι_comp_indBotCounit A)

/-- The downward dimension-shifting short complex has maps the dimension-shift inclusion and the
projection onto `A`. -/
theorem dimensionShiftDownSES_def (A : Rep k G) :
    dimensionShiftDownSES A = ShortComplex.mk (dimensionShiftDownι A) (indBotCounit A)
      (dimensionShiftDownι_comp_indBotCounit A) :=
  (rfl)

/-- The short complex `dimensionShiftDown A ⟶ Ind_⊥^G A ⟶ A` is short exact. -/
theorem dimensionShiftDownSES_shortExact (A : Rep k G) :
    (dimensionShiftDownSES A).ShortExact :=
  TauCeti.kernelSequence_shortExact (indBotCounit A)

/-- The downward dimension-shifting short complex stays short exact after restriction along any
monoid homomorphism `f : H →* G`. -/
theorem dimensionShiftDownSES_res_shortExact (A : Rep k G) {H : Type*} [Monoid H] (f : H →* G) :
    ((dimensionShiftDownSES A).map (resFunctor f)).ShortExact :=
  (shortExact_res f).mpr (dimensionShiftDownSES_shortExact A)

/-- The downward dimension-shifting short complex stays short exact after tensoring on the left
with any representation `M`: the projection from the induced module has the `k`-linear section
`a ↦ ⟦1 ⊗ₜ a⟧`. -/
theorem dimensionShiftDownSES_tensorLeft_shortExact (A M : Rep k G) :
    ((dimensionShiftDownSES A).map (tensorLeft M)).ShortExact := by
  have : Mono (dimensionShiftDownSES A).f := (dimensionShiftDownSES_shortExact A).mono_f
  exact shortExact_map_tensorLeft_of_rightInverse (dimensionShiftDownSES_shortExact A).exact M
    (rightInverse_indBotCounit A)

/-- The downward dimension shift preserves projectivity over `k`. -/
instance projective_dimensionShiftDown (M : Rep k G) [Module.Projective k M.V] :
    Module.Projective k (dimensionShiftDown M).V := by
  have hD := dimensionShiftDownSES_shortExact M
  have := hD.mono_f
  obtain ⟨r, hr, -⟩ := hD.exact.rep_exists_leftInverse_of_rightInverse
    (rightInverse_indBotCounit M)
  have : Module.Projective k (indBot k G M.V).V := .of_equiv (indBotEquivFinsupp k G M.V).symm
  exact .of_split (dimensionShiftDownι M).hom.toLinearMap r (LinearMap.ext hr)

/-! ### Morphisms from the downward sequence to a short exact sequence -/

/-- The morphism from the downward dimension-shifting sequence of `M` to a short exact sequence `S`
attached to a morphism `m : M ⟶ S.X₃` and a `k`-linear lift `s` of `m` to `S.X₂`: it is `m` on the
last term, and `⟦g ⊗ₜ a⟧ ↦ g⁻¹ • s a` on the middle term. -/
def _root_.CategoryTheory.ShortComplex.Exact.fromDimensionShiftDownSES {S : ShortComplex (Rep k G)}
    (hS : S.Exact) [Mono S.f] {M : Rep k G} (m : M ⟶ S.X₃)
    {s : M.V →ₗ[k] S.X₂.V} (hs : ∀ a, S.g.hom (s a) = m.hom a) :
    dimensionShiftDownSES M ⟶ S :=
  { τ₁ := hS.lift (dimensionShiftDownι M ≫ fromIndBot S.X₂ s)
      (by rw [Category.assoc, fromIndBot_comp_eq S.g m hs,
        dimensionShiftDownι_comp_indBotCounit_assoc, zero_comp])
    τ₂ := fromIndBot S.X₂ s
    τ₃ := m
    comm₁₂ := hS.lift_f _ _
    comm₂₃ := fromIndBot_comp_eq S.g m hs }

/-- The first component of the morphism attached to `m` and `s`, followed by the inclusion of `S.X₁`
into `S.X₂`. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.ShortComplex.Exact.fromDimensionShiftDownSES_τ₁_f
    {S : ShortComplex (Rep k G)} (hS : S.Exact) [Mono S.f] {M : Rep k G} (m : M ⟶ S.X₃)
    {s : M.V →ₗ[k] S.X₂.V} (hs : ∀ a, S.g.hom (s a) = m.hom a) :
    (hS.fromDimensionShiftDownSES m hs).τ₁ ≫ S.f = dimensionShiftDownι M ≫ fromIndBot S.X₂ s :=
  hS.lift_f _ _

/-- The middle component of the morphism attached to `m` and `s`. -/
@[simp]
theorem _root_.CategoryTheory.ShortComplex.Exact.fromDimensionShiftDownSES_τ₂
    {S : ShortComplex (Rep k G)} (hS : S.Exact) [Mono S.f] {M : Rep k G} (m : M ⟶ S.X₃)
    {s : M.V →ₗ[k] S.X₂.V} (hs : ∀ a, S.g.hom (s a) = m.hom a) :
    (hS.fromDimensionShiftDownSES m hs).τ₂ = fromIndBot S.X₂ s := (rfl)

/-- The last component of the morphism attached to `m` and `s`. -/
@[simp]
theorem _root_.CategoryTheory.ShortComplex.Exact.fromDimensionShiftDownSES_τ₃
    {S : ShortComplex (Rep k G)} (hS : S.Exact) [Mono S.f] {M : Rep k G} (m : M ⟶ S.X₃)
    {s : M.V →ₗ[k] S.X₂.V} (hs : ∀ a, S.g.hom (s a) = m.hom a) :
    (hS.fromDimensionShiftDownSES m hs).τ₃ = m := (rfl)

/-- A morphism `m : M ⟶ S.X₃` from a representation that is projective over `k` extends to a
morphism from the downward dimension-shifting sequence of `M` to the short exact sequence `S`. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.exists_dimensionShiftDownSES_hom_τ₃_eq
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) {M : Rep k G} [Module.Projective k M.V]
    (m : M ⟶ S.X₃) :
    ∃ Φ : dimensionShiftDownSES M ⟶ S, Φ.τ₃ = m := by
  have := hS.epi_g
  have := hS.mono_f
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S.g.hom.toLinearMap m.hom.toLinearMap
    ((epi_iff_surjective S.g).1 inferInstance)
  exact ⟨hS.exact.fromDimensionShiftDownSES m (LinearMap.congr_fun hs),
    hS.exact.fromDimensionShiftDownSES_τ₃ m _⟩

/-! ### Functoriality of the dimension-shifting sequences -/

/-- The morphism induced on the upward dimension shift by a representation morphism. -/
def dimensionShiftUpMap {A B : Rep k G} (f : A ⟶ B) :
    dimensionShiftUp A ⟶ dimensionShiftUp B :=
  cokernel.map (coindBotUnit A) (coindBotUnit B) f (coindBotMap f)
    (coindBotUnit_naturality f)

/-- The map on upward shifts commutes with their quotient projections. -/
@[reassoc (attr := simp)]
theorem dimensionShiftUpπ_naturality {A B : Rep k G} (f : A ⟶ B) :
    dimensionShiftUpπ A ≫ dimensionShiftUpMap f =
      coindBotMap f ≫ dimensionShiftUpπ B :=
  cokernel.π_desc _ _ _

/-- The upward shift map preserves identity morphisms. -/
@[simp]
theorem dimensionShiftUpMap_id (A : Rep k G) : dimensionShiftUpMap (𝟙 A) = 𝟙 _ := by
  apply (cancel_epi (dimensionShiftUpπ A)).mp
  simp

/-- The upward shift map preserves composition. -/
@[simp]
theorem dimensionShiftUpMap_comp {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    dimensionShiftUpMap (f ≫ g) = dimensionShiftUpMap f ≫ dimensionShiftUpMap g := by
  apply (cancel_epi (dimensionShiftUpπ A)).mp
  simp

/-- The morphism of upward dimension-shifting short complexes induced by a coefficient
morphism. -/
def dimensionShiftUpSESMap {A B : Rep k G} (f : A ⟶ B) :
    dimensionShiftUpSES A ⟶ dimensionShiftUpSES B :=
  { τ₁ := f
    τ₂ := coindBotMap f
    τ₃ := dimensionShiftUpMap f
    comm₁₂ := coindBotUnit_naturality f
    comm₂₃ := (dimensionShiftUpπ_naturality f).symm }

/-- The first component of the upward sequence morphism. -/
@[simp]
theorem dimensionShiftUpSESMap_τ₁ {A B : Rep k G} (f : A ⟶ B) :
    (dimensionShiftUpSESMap f).τ₁ = f := (rfl)

/-- The middle component of the upward sequence morphism. -/
@[simp]
theorem dimensionShiftUpSESMap_τ₂ {A B : Rep k G} (f : A ⟶ B) :
    (dimensionShiftUpSESMap f).τ₂ = coindBotMap f := (rfl)

/-- The last component of the upward sequence morphism. -/
@[simp]
theorem dimensionShiftUpSESMap_τ₃ {A B : Rep k G} (f : A ⟶ B) :
    (dimensionShiftUpSESMap f).τ₃ = dimensionShiftUpMap f := (rfl)

/-- The morphism induced on the downward dimension shift by a representation morphism. -/
def dimensionShiftDownMap {A B : Rep k G} (f : A ⟶ B) :
    dimensionShiftDown A ⟶ dimensionShiftDown B :=
  kernel.map (indBotCounit A) (indBotCounit B) (indBotMap f) f
    (indBotCounit_naturality f).symm

/-- The map on downward shifts commutes with their inclusions into induced modules. -/
@[reassoc (attr := simp)]
theorem dimensionShiftDownι_naturality {A B : Rep k G} (f : A ⟶ B) :
    dimensionShiftDownMap f ≫ dimensionShiftDownι B =
      dimensionShiftDownι A ≫ indBotMap f :=
  kernel.lift_ι _ _ _

/-- The downward shift map preserves identity morphisms. -/
@[simp]
theorem dimensionShiftDownMap_id (A : Rep k G) : dimensionShiftDownMap (𝟙 A) = 𝟙 _ := by
  apply (cancel_mono (dimensionShiftDownι A)).mp
  simp

/-- The downward shift map preserves composition. -/
@[simp]
theorem dimensionShiftDownMap_comp {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    dimensionShiftDownMap (f ≫ g) = dimensionShiftDownMap f ≫ dimensionShiftDownMap g := by
  apply (cancel_mono (dimensionShiftDownι C)).mp
  simp

/-- The morphism of downward dimension-shifting short complexes induced by a coefficient
morphism. -/
def dimensionShiftDownSESMap {A B : Rep k G} (f : A ⟶ B) :
    dimensionShiftDownSES A ⟶ dimensionShiftDownSES B :=
  { τ₁ := dimensionShiftDownMap f
    τ₂ := indBotMap f
    τ₃ := f
    comm₁₂ := dimensionShiftDownι_naturality f
    comm₂₃ := indBotCounit_naturality f }

/-- The first component of the downward sequence morphism. -/
@[simp]
theorem dimensionShiftDownSESMap_τ₁ {A B : Rep k G} (f : A ⟶ B) :
    (dimensionShiftDownSESMap f).τ₁ = dimensionShiftDownMap f := (rfl)

/-- The middle component of the downward sequence morphism. -/
@[simp]
theorem dimensionShiftDownSESMap_τ₂ {A B : Rep k G} (f : A ⟶ B) :
    (dimensionShiftDownSESMap f).τ₂ = indBotMap f := (rfl)

/-- The last component of the downward sequence morphism. -/
@[simp]
theorem dimensionShiftDownSESMap_τ₃ {A B : Rep k G} (f : A ⟶ B) :
    (dimensionShiftDownSESMap f).τ₃ = f := (rfl)

end Rep
