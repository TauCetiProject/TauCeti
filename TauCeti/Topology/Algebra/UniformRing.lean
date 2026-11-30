/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Algebra.UniformRing
public import TauCeti.Topology.Algebra.Star.Completion

/-!
# Completions of uniform topological rings

Results about `UniformSpace.Completion` as a ring: extensionality for continuous ring
homomorphisms, comparison across equal uniformities, the identification of a complete
Hausdorff ring with its completion, the ring and star structures on completions of nonunital
rings, and extensions of continuous nonunital algebra and `⋆`-algebra homomorphisms from
completions.

`UniformSpace.Completion.ringHom_ext_of_continuous` is `UniformSpace.Completion.ext` for ring
homomorphisms: two continuous ring homomorphisms out of `Completion R` that agree after composing
with the coercion from `R` are equal. `R` is a topological ring carrying a compatible uniform
additive-group structure, and nothing more: neither `CompleteSpace` nor `T0Space` is required, and
`R` need not be commutative. This extensionality principle lets consumers state uniqueness on
the base ring instead of on the completion.

## The completion of a complete separated ring is itself

`UniformSpace.Completion.completeRingEquivSelf`: for a complete Hausdorff topological ring
`S`, the extension of the identity is a ring isomorphism `UniformSpace.Completion S ≃+* S`.
Its underlying function is that of the uniform bijection `UniformCompletion.completeEquivSelf`,
and its inverse is the canonical map from `S` into its completion.

The rest of the self-equivalence material is read off that identification. The isomorphism
is uniformly continuous
because `UniformCompletion.completeEquivSelf` is a uniform equivalence, and its inverse is
uniformly continuous because it *is* the canonical map into the completion. Over a base ring
`R` acting by *uniformly continuous* scalar multiplication the same map is `R`-linear, giving
`UniformSpace.Completion.completeAlgEquivSelf`. Uniform continuity of the action is not a
convenience: it is what makes the completion an `R`-algebra in the first place, since that is
what `UniformSpace.Completion.algebra` requires.

## Completions of nonunital rings and star structures

Mathlib's `UniformSpace.Completion.ring` completes unital topological rings. Completions of
nonunital rings arise as soon as an algebra without unit is completed, for example the convolution
algebra of compactly supported functions on a noncompact group. Following Mathlib's construction
for rings, multiplication extends by continuity to the completion of any uniform space with a
multiplication, `UniformSpace.Completion.instMul`, and the inclusion is multiplicative when
multiplication is continuous, `UniformSpace.Completion.coe_mul'`. The axioms of a nonunital
topological ring, and compatibility with scalars, pass to the completion. For a ring with unit
the multiplication is Mathlib's.

The star operation on the completion of a uniform additive group, and its star monoid and star
module laws, are in `TauCeti.Topology.Algebra.Star.Completion`. For a nonunital topological ring
with continuous star, the star ring law passes to the completion as well, and the coercion into
the completion is a nonunital `⋆`-algebra homomorphism
`UniformSpace.Completion.coeNonUnitalStarAlgHom`. Bundling continuous nonunital algebra,
nonunital `⋆`-algebra, and unital `⋆`-algebra homomorphisms into complete separated targets yields
`NonUnitalAlgHom.fromCompletion`, `NonUnitalStarAlgHom.fromCompletion`, and
`StarAlgHom.fromCompletion`.

## Comparison across equal uniformities

`RingHom.completionCoe_comp_heq` compares the coercion for two *equal* uniformities on the same
ring: following a fixed map by the coercion gives heterogeneously equal composites. It uses `HEq`
because the completion types depend on their uniformities.

`TauCeti.completionRingHom_heq_of_uniformSpace_eq` transports the characterization of a continuous
ring homomorphism between completions across equal source and target uniformities. The completed
rings may be noncommutative, and the fixed source of their structure maps may be a nonassociative
semiring. `TauCeti.ringHom_flat_of_completion_heq` transports flatness across such a heterogeneous
equality of maps, and `TauCeti.ringHom_flat_of_heq_of_uniformSpace_eq` gives the same transport for
maps from a fixed commutative ring into completions.

## Main definitions

* `UniformSpace.Completion.completeRingEquivSelf`: the ring isomorphism
  `UniformSpace.Completion S ≃+* S`.
* `UniformSpace.Completion.completeAlgEquivSelf`: the same map as an `R`-algebra equivalence,
  for a complete Hausdorff topological `R`-algebra `S` whose scalar multiplication by `R` is
  uniformly continuous (`UniformContinuousConstSMul R S`).
* `UniformSpace.Completion.mapAlgHom`: the `R`-algebra map of completions induced by a
  continuous `R`-algebra map.
* `UniformSpace.Completion.mapAlgEquiv`: the `R`-algebra isomorphism of completions induced by
  an `R`-algebra isomorphism that is continuous in both directions.
* `UniformSpace.Completion.coeNonUnitalStarAlgHom`: the canonical completion map of a uniform
  nonunital `⋆`-algebra into its completion (an embedding when the source is separated), as a
  nonunital `⋆`-algebra homomorphism.
* `NonUnitalAlgHom.fromCompletion`: extension of a continuous semilinear nonunital algebra
  homomorphism into a complete separated target from `UniformSpace.Completion`.
* `NonUnitalStarAlgHom.fromCompletion`: extension of a continuous nonunital `⋆`-algebra
  homomorphism into a complete separated target from `UniformSpace.Completion`.
* `StarAlgHom.fromCompletion`: extension of a continuous unital `⋆`-algebra homomorphism into a
  complete separated target from `UniformSpace.Completion`.

## Main results

* `RingHom.completionCoe_comp_heq`: equal uniformities on the codomain give heterogeneously equal
  composites with the coercion into the completion.
* `TauCeti.completionRingHom_heq_of_uniformSpace_eq`: compares continuous ring homomorphisms
  between completions for equal source and target uniformities.
* `TauCeti.ringHom_flat_of_completion_heq` and
  `TauCeti.ringHom_flat_of_heq_of_uniformSpace_eq`: transport flatness across heterogeneous map
  equalities between completions, or from a fixed ring into completions.
* `UniformSpace.Completion.ringHom_ext_of_continuous`: two continuous ring homomorphisms out of
  a completion that agree on the image of the coercion are equal.
* `UniformSpace.Completion.continuous_mapRingEquiv` and
  `UniformSpace.Completion.continuous_mapRingEquiv_symm`: the isomorphism of completions induced
  by a topological ring isomorphism is continuous in both directions.
* `UniformSpace.Completion.mapAlgHom_coe` and `UniformSpace.Completion.continuous_mapAlgHom`:
  the algebra map of completions extends the given map and is continuous.
* `UniformSpace.Completion.mapAlgHom_id` and `UniformSpace.Completion.mapAlgHom_comp`:
  the lift of algebra maps to completions is functorial. The projection lemmas
  `UniformSpace.Completion.toRingHom_mapAlgHom` and `UniformSpace.Completion.toAlgHom_mapAlgEquiv`
  relate the lifts of ring maps, algebra maps and algebra isomorphisms.
* `UniformSpace.Completion.mapAlgEquiv_coe` and `UniformSpace.Completion.continuous_mapAlgEquiv`:
  the algebra isomorphism of completions extends the given isomorphism and is continuous.
* `UniformSpace.Completion.mapAlgEquiv_symm` and
  `UniformSpace.Completion.continuous_mapAlgEquiv_symm`: its inverse is the algebra isomorphism
  induced by the inverse, and is continuous.
* `UniformSpace.Completion.mapAlgEquiv_refl` and `UniformSpace.Completion.mapAlgEquiv_trans`:
  the lift to completions is functorial; `UniformSpace.Completion.toRingEquiv_mapAlgEquiv`
  identifies its underlying ring isomorphism with `UniformSpace.Completion.mapRingEquiv`.
* `UniformSpace.Completion.coe_completeRingEquivSelf` and
  `UniformSpace.Completion.coe_completeRingEquivSelf_symm`: the isomorphism is
  `UniformCompletion.completeEquivSelf` and its inverse is the coercion into the completion.
* `UniformSpace.Completion.instNonUnitalRing` and `UniformSpace.Completion.instStarRing`: the
  completion of a nonunital topological ring is a nonunital ring, and a star ring when the star
  operation is continuous.
* `UniformSpace.Completion.extension_mul`: extending a uniformly continuous multiplicative map into
  a complete separated space preserves multiplication.
* `UniformSpace.Completion.uniformContinuous_completeRingEquivSelf` and
  `UniformSpace.Completion.uniformContinuous_completeRingEquivSelf_symm`: both directions are
  uniformly continuous, hence continuous by `UniformContinuous.continuous`.
-/

public section

namespace UniformSpace.Completion

section Congr

/-- **Following a fixed map by the coercion into a completion depends on the uniformity only
through the instance.** For two equal uniformities on `S`, the composites
`R →+* S → UniformSpace.Completion S` agree.

The conclusion is `HEq` rather than `=` because the type `UniformSpace.Completion S` mentions the
uniformity on `S`, so the two composites do not share a codomain. A caller holding an equation
between uniformities — rather than a defeq — is the intended consumer. -/
theorem _root_.RingHom.completionCoe_comp_heq {R S : Type*} [NonAssocSemiring R] [Ring S]
    (f : R →+* S)
    {u₁ u₂ : UniformSpace S} (hu : u₁ = u₂)
    (t₁ : @IsTopologicalRing S u₁.toTopologicalSpace _)
    (t₂ : @IsTopologicalRing S u₂.toTopologicalSpace _)
    (g₁ : @IsUniformAddGroup S u₁ _) (g₂ : @IsUniformAddGroup S u₂ _) :
    HEq ((@coeRingHom S _ u₁ t₁ g₁).comp f) ((@coeRingHom S _ u₂ t₂ g₂).comp f) := by
  subst hu
  rfl

end Congr

section Ext

variable {R : Type*} [Ring R] [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
  {B : Type*} [NonAssocSemiring B] [TopologicalSpace B] [T2Space B]

/-- The ring homomorphism `coeRingHom` is the coercion of `R` into its completion. -/
@[simp]
theorem coeRingHom_apply (a : R) : coeRingHom a = (a : Completion R) :=
  (rfl)

/-- **Maps out of a completion are determined on the image of the coercion.** Two continuous
ring homomorphisms `R̂ → B` into a non-associative semiring carrying a Hausdorff topology that
agree after composing with `coeRingHom` are equal.

This is `UniformSpace.Completion.ext` packaged for ring homomorphisms: composing with `coeRingHom`
is restriction along the coercion, and density of the image does the rest. Nothing is asked of `B`
beyond a non-associative semiring structure and a Hausdorff topology — no compatibility between the
two is used — and `R` need not be commutative. -/
theorem ringHom_ext_of_continuous {g h : Completion R →+* B} (hg : Continuous g)
    (hh : Continuous h) (hcomp : g.comp coeRingHom = h.comp coeRingHom) : g = h :=
  DFunLike.ext' (ext hg hh fun x ↦ congrArg (fun k : R →+* B ↦ k x) hcomp)

end Ext

section MapRingEquiv

variable {α β : Type*} [Ring α] [UniformSpace α] [IsTopologicalRing α] [IsUniformAddGroup α]
  [Ring β] [UniformSpace β] [IsTopologicalRing β] [IsUniformAddGroup β]

/-- The ring isomorphism of completions induced by a topological ring isomorphism is continuous:
its underlying map is `UniformSpace.Completion.map`. -/
@[fun_prop, continuity]
theorem continuous_mapRingEquiv (f : α ≃+* β) (hf : Continuous f) (hf' : Continuous f.symm) :
    Continuous (mapRingEquiv f hf hf') :=
  continuous_map.congr fun x ↦ (mapRingEquiv_apply f hf hf' x).symm

/-- The inverse of the ring isomorphism of completions induced by a topological ring isomorphism
is continuous. -/
@[fun_prop, continuity]
theorem continuous_mapRingEquiv_symm (f : α ≃+* β) (hf : Continuous f) (hf' : Continuous f.symm) :
    Continuous (mapRingEquiv f hf hf').symm :=
  continuous_map.congr fun x ↦ (mapRingEquiv_symm_apply f hf hf' x).symm

end MapRingEquiv

section MapAlg

variable {R : Type*} [CommSemiring R]
  {α β : Type*} [Ring α] [UniformSpace α] [IsTopologicalRing α] [IsUniformAddGroup α]
  [Algebra R α] [UniformContinuousConstSMul R α]
  [Ring β] [UniformSpace β] [IsTopologicalRing β] [IsUniformAddGroup β]
  [Algebra R β] [UniformContinuousConstSMul R β]

/-- A continuous `R`-algebra map induces an `R`-algebra map between the completions. -/
noncomputable def mapAlgHom (f : α →ₐ[R] β) (hf : Continuous f) :
    Completion α →ₐ[R] Completion β where
  toRingHom := mapRingHom (f : α →+* β) hf
  commutes' r := by
    rw [RingHom.toFun_eq_coe, algebraMap_def, algebraMap_def,
      mapRingHom_coe (f := (f : α →+* β)) hf, AlgHom.coe_toRingHom, f.commutes]

/-- The ring homomorphism underlying `mapAlgHom f` is the completion of the underlying ring map. -/
@[simp]
theorem toRingHom_mapAlgHom (f : α →ₐ[R] β) (hf : Continuous f) :
    (mapAlgHom f hf : Completion α →+* Completion β) = mapRingHom (f : α →+* β) hf :=
  (rfl)

/-- The algebra map of completions acts by the underlying completion map. -/
theorem coe_mapAlgHom (f : α →ₐ[R] β) (hf : Continuous f) :
    (mapAlgHom f hf : Completion α → Completion β) = Completion.map f :=
  (rfl)

/-- The map of completions induced by `f` agrees with `f` on the original algebra. -/
@[simp]
theorem mapAlgHom_coe (f : α →ₐ[R] β) (hf : Continuous f) (a : α) :
    mapAlgHom f hf a = (f a : Completion β) := by
  rw [coe_mapAlgHom, map_coe (uniformContinuous_addMonoidHom_of_continuous (f := f) hf)]

/-- The algebra map of completions induced by a continuous algebra map is continuous. -/
@[fun_prop, continuity]
theorem continuous_mapAlgHom (f : α →ₐ[R] β) (hf : Continuous f) :
    Continuous (mapAlgHom f hf) := by
  rw [coe_mapAlgHom]
  exact continuous_map

/-- The identity algebra map lifts to the identity of the completion. -/
@[simp]
theorem mapAlgHom_id :
    mapAlgHom (AlgHom.id R α) (by rw [AlgHom.coe_id]; exact continuous_id) =
      AlgHom.id R (Completion α) := by
  apply AlgHom.toRingHom_injective
  simpa only [toRingHom_mapAlgHom, AlgHom.id_toRingHom] using (mapRingHom_id (α := α))

/-- An `R`-algebra isomorphism `α ≃ₐ[R] β` between topological rings, continuous in both
directions, lifts to an `R`-algebra isomorphism between their completions. Its underlying ring
isomorphism is `UniformSpace.Completion.mapRingEquiv` (`toRingEquiv_mapAlgEquiv`). -/
noncomputable def mapAlgEquiv (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm) :
    Completion α ≃ₐ[R] Completion β :=
  .ofRingEquiv (f := mapRingEquiv f.toRingEquiv (by rwa [AlgEquiv.coe_toRingEquiv])
      (by rwa [AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv])) fun r ↦ by
    simp [mapRingEquiv_apply, algebraMap_def,
      map_coe (uniformContinuous_addMonoidHom_of_continuous (f := f) hf)]

/-- The ring isomorphism underlying `mapAlgEquiv f` is `UniformSpace.Completion.mapRingEquiv`. -/
@[simp]
theorem toRingEquiv_mapAlgEquiv (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm) :
    (mapAlgEquiv f hf hf').toRingEquiv = mapRingEquiv f.toRingEquiv
      (by rwa [AlgEquiv.coe_toRingEquiv])
      (by rwa [AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv]) :=
  (rfl)

/-- The algebra isomorphism of completions induced by `f` is `UniformSpace.Completion.map f`. -/
theorem mapAlgEquiv_apply (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm)
    (x : Completion α) : mapAlgEquiv f hf hf' x = Completion.map f x := by
  rw [← AlgEquiv.coe_toRingEquiv (mapAlgEquiv f hf hf'), toRingEquiv_mapAlgEquiv,
    mapRingEquiv_apply, AlgEquiv.coe_toRingEquiv]

/-- The underlying algebra map of the lifted isomorphism is the lift of the underlying map. -/
@[simp]
theorem toAlgHom_mapAlgEquiv (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm) :
    (mapAlgEquiv f hf hf').toAlgHom = mapAlgHom f.toAlgHom (by rwa [AlgEquiv.coe_toAlgHom]) :=
  AlgHom.ext fun x ↦ by
    rw [AlgEquiv.coe_toAlgHom, mapAlgEquiv_apply, coe_mapAlgHom, AlgEquiv.coe_toAlgHom]

/-- The inverse of the algebra isomorphism of completions induced by `f` is
`UniformSpace.Completion.map f.symm`. -/
theorem mapAlgEquiv_symm_apply (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm)
    (y : Completion β) : (mapAlgEquiv f hf hf').symm y = Completion.map f.symm y := by
  rw [← AlgEquiv.coe_toRingEquiv (mapAlgEquiv f hf hf').symm, AlgEquiv.symm_toRingEquiv,
    toRingEquiv_mapAlgEquiv, mapRingEquiv_symm_apply, AlgEquiv.toRingEquiv_symm,
    AlgEquiv.coe_toRingEquiv]

/-- The inverse of the algebra isomorphism of completions induced by `f` is the one induced by
`f.symm`. -/
@[simp]
theorem mapAlgEquiv_symm (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm) :
    (mapAlgEquiv f hf hf').symm = mapAlgEquiv f.symm hf' (by rwa [AlgEquiv.symm_symm]) :=
  AlgEquiv.ext fun y ↦ by rw [mapAlgEquiv_symm_apply, mapAlgEquiv_apply]

/-- The algebra isomorphism of completions induced by `f` extends `f`. -/
@[simp]
theorem mapAlgEquiv_coe (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm) (a : α) :
    mapAlgEquiv f hf hf' a = (f a : Completion β) := by
  rw [mapAlgEquiv_apply, map_coe (uniformContinuous_addMonoidHom_of_continuous (f := f) hf)]

/-- The algebra isomorphism of completions induced by a topological algebra isomorphism is
continuous. -/
@[fun_prop, continuity]
theorem continuous_mapAlgEquiv (f : α ≃ₐ[R] β) (hf : Continuous f) (hf' : Continuous f.symm) :
    Continuous (mapAlgEquiv f hf hf') :=
  continuous_map.congr fun x ↦ (mapAlgEquiv_apply f hf hf' x).symm

/-- The inverse of the algebra isomorphism of completions induced by a topological algebra
isomorphism is continuous. -/
@[fun_prop, continuity]
theorem continuous_mapAlgEquiv_symm (f : α ≃ₐ[R] β) (hf : Continuous f)
    (hf' : Continuous f.symm) : Continuous (mapAlgEquiv f hf hf').symm :=
  continuous_map.congr fun y ↦ (mapAlgEquiv_symm_apply f hf hf' y).symm

/-- The identity algebra isomorphism lifts to the identity of the completion. -/
@[simp]
theorem mapAlgEquiv_refl :
    mapAlgEquiv (AlgEquiv.refl : α ≃ₐ[R] α) continuous_id continuous_id = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ congrFun map_id x

variable {γ : Type*} [Ring γ] [UniformSpace γ] [IsTopologicalRing γ] [IsUniformAddGroup γ]
  [Algebra R γ] [UniformContinuousConstSMul R γ]

/-- Lifting algebra maps to completions respects composition. -/
theorem mapAlgHom_comp (f : α →ₐ[R] β) (g : β →ₐ[R] γ) (hf : Continuous f) (hg : Continuous g) :
    mapAlgHom (g.comp f) (by rw [AlgHom.coe_comp]; exact hg.comp hf) =
      (mapAlgHom g hg).comp (mapAlgHom f hf) := by
  apply AlgHom.toRingHom_injective
  simpa only [toRingHom_mapAlgHom, AlgHom.comp_toRingHom] using
    (mapRingHom_comp (f := (f : α →+* β)) (g := (g : β →+* γ)) hg hf).symm

/-- Lifting algebra isomorphisms to completions respects composition. -/
theorem mapAlgEquiv_trans (f : α ≃ₐ[R] β) (g : β ≃ₐ[R] γ) (hf : Continuous f)
    (hf' : Continuous f.symm) (hg : Continuous g) (hg' : Continuous g.symm) :
    mapAlgEquiv (f.trans g) ((hg.comp hf).congr fun a ↦ (f.trans_apply g a).symm)
        ((hf'.comp hg').congr fun c ↦ (f.symm_trans_apply g c).symm) =
      (mapAlgEquiv f hf hf').trans (mapAlgEquiv g hg hg') :=
  AlgEquiv.ext <| congrFun <| ext (continuous_mapAlgEquiv _ _ _)
    ((continuous_mapAlgEquiv g hg hg').comp (continuous_mapAlgEquiv f hf hf')) fun a ↦ by
      rw [mapAlgEquiv_coe, AlgEquiv.trans_apply, AlgEquiv.trans_apply, mapAlgEquiv_coe,
        mapAlgEquiv_coe]

end MapAlg

/-! ## Completions of nonunital rings and star structures -/

noncomputable section NonUnital

open IsDenseInducing Function

/-! ### Multiplication -/

section Mul

variable {α : Type*} [UniformSpace α]

/-- Multiplication on the completion: the extension by continuity of multiplication on the dense
image of `α`. For a ring with unit it is Mathlib's `UniformSpace.Completion.mul`. -/
instance instMul [Mul α] : Mul (Completion α) :=
  ⟨curry <| (isDenseInducing_coe.prodMap isDenseInducing_coe).extend ((↑) ∘ uncurry (· * ·))⟩

/-- The inclusion into the completion is multiplicative, without assuming a unit. -/
@[norm_cast]
theorem coe_mul' [Mul α] [ContinuousMul α] (a b : α) :
    ((a * b : α) : Completion α) = a * b :=
  ((isDenseInducing_coe.prodMap isDenseInducing_coe).extend_eq
      ((continuous_coe α).comp continuous_mul) (a, b)).symm

/-- Extending a uniformly continuous multiplicative map into a complete separated uniform space
preserves multiplication. -/
theorem extension_mul {E F : Type*} [UniformSpace E] [Mul E] [ContinuousMul E]
    [ContinuousMul (Completion E)] [UniformSpace F] [T0Space F] [CompleteSpace F] [Mul F]
    [ContinuousMul F] {f : E → F} (hf : UniformContinuous f)
    (hmul : ∀ a b : E, f (a * b) = f a * f b) (x y : Completion E) :
    Completion.extension f (x * y) = Completion.extension f x * Completion.extension f y := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b => simp only [← coe_mul', extension_coe hf, hmul]

/-- Mapping a uniformly continuous multiplicative map to completions preserves multiplication. -/
protected theorem map_mul {E F : Type*} [UniformSpace E] [Mul E] [ContinuousMul E]
    [ContinuousMul (Completion E)] [UniformSpace F] [Mul F] [ContinuousMul F]
    [ContinuousMul (Completion F)] {f : E → F} (hf : UniformContinuous f)
    (hmul : ∀ a b : E, f (a * b) = f a * f b) (x y : Completion E) :
    Completion.map f (x * y) = Completion.map f x * Completion.map f y :=
  extension_mul (uniformContinuous_coe F |>.comp hf)
    (fun a b => by simp only [Function.comp_apply, hmul, coe_mul']) x y

variable [NonUnitalNonAssocRing α] [IsTopologicalRing α] [IsUniformAddGroup α]

/-- Multiplication on the completion of a nonunital topological ring is continuous. -/
instance instContinuousMulOfNonUnital : ContinuousMul (Completion α) where
  continuous_mul := by
    let m := (AddMonoidHom.mul : α →+ α →+ α).compr₂ toCompl
    have : Continuous fun p : α × α => m p.1 p.2 := (continuous_coe α).comp continuous_mul
    have di : IsDenseInducing (toCompl : α → Completion α) := isDenseInducing_coe
    exact (di.extend_Z_bilin di this :)

/-- The completion of a nonunital, nonassociative topological ring is a nonunital,
nonassociative ring. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (Completion α) where
  zero_mul a :=
    Completion.induction_on a (isClosed_eq (by fun_prop) continuous_const)
      fun a => by rw [← coe_zero, ← coe_mul', zero_mul]
  mul_zero a :=
    Completion.induction_on a (isClosed_eq (by fun_prop) continuous_const)
      fun a => by rw [← coe_zero, ← coe_mul', mul_zero]
  left_distrib a b c :=
    Completion.induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b c => by simp only [← coe_add, ← coe_mul', mul_add]
  right_distrib a b c :=
    Completion.induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b c => by simp only [← coe_add, ← coe_mul', add_mul]

/-- The completion of a nonunital topological ring is a topological ring. -/
instance instIsTopologicalRing : IsTopologicalRing (Completion α) where

/-- Scalars that associate with multiplication on `α` associate with it on the completion. -/
instance instIsScalarTowerMul {R : Type*} [Monoid R] [DistribMulAction R α]
    [UniformContinuousConstSMul R α] [IsScalarTower R α α] :
    IsScalarTower R (Completion α) (Completion α) where
  smul_assoc r a b :=
    Completion.induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b => by simp only [smul_eq_mul, ← coe_smul, ← coe_mul', smul_mul_assoc]

/-- Scalars that commute with multiplication on `α` commute with it on the completion. -/
instance instSMulCommClassMul {R : Type*} [Monoid R] [DistribMulAction R α]
    [UniformContinuousConstSMul R α] [SMulCommClass R α α] :
    SMulCommClass R (Completion α) (Completion α) where
  smul_comm r a b :=
    Completion.induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b => by simp only [smul_eq_mul, ← coe_smul, ← coe_mul', mul_smul_comm]

end Mul

section NonUnitalRing

variable {α : Type*} [UniformSpace α] [NonUnitalRing α] [IsTopologicalRing α]
  [IsUniformAddGroup α]

/-- The completion of a nonunital topological ring is a nonunital ring. -/
instance instNonUnitalRing : NonUnitalRing (Completion α) where
  __ : NonUnitalNonAssocRing (Completion α) := inferInstance
  mul_assoc a b c :=
    Completion.induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b c => by simp only [← coe_mul', mul_assoc]

end NonUnitalRing

/-! ### Star rings -/

section StarRing

variable {α : Type*} [UniformSpace α] [NonUnitalNonAssocRing α] [IsTopologicalRing α]
  [IsUniformAddGroup α] [StarRing α] [ContinuousStar α]

/-- The completion of a nonunital topological star ring with continuous star is a star ring. -/
instance instStarRing : StarRing (Completion α) where
  star_add := star_add
  star_mul a b :=
    Completion.induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b => by simp only [← coe_mul', ← coe_star, star_mul]

section CoeNonUnitalStarAlgHom

variable (R : Type*) {E : Type*} [Monoid R]
  [NonUnitalNonAssocRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [StarAddMonoid E] [ContinuousStar E] [DistribMulAction R E] [UniformContinuousConstSMul R E]

/-- The canonical completion map of a uniform nonunital `⋆`-algebra into its completion (an
embedding when the source is separated), as a nonunital `⋆`-algebra homomorphism. -/
def coeNonUnitalStarAlgHom : E →⋆ₙₐ[R] Completion E where
  toFun := (↑)
  map_smul' := coe_smul
  map_zero' := coe_zero
  map_add' := coe_add
  map_mul' := coe_mul'
  map_star' := coe_star

@[simp]
theorem coe_coeNonUnitalStarAlgHom :
    ⇑(coeNonUnitalStarAlgHom R : E →⋆ₙₐ[R] Completion E) = (↑) :=
  (rfl)

end CoeNonUnitalStarAlgHom

end StarRing

end NonUnital

variable (S : Type*) [Ring S] [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
  [CompleteSpace S] [T0Space S]

/-- The extension of the identity ring homomorphism and the uniform bijection
`UniformCompletion.completeEquivSelf` are the same function: both are
`UniformSpace.Completion.extension id`. -/
private theorem coe_extensionHom_id :
    ⇑(extensionHom (RingHom.id S) continuous_id) =
      ⇑(UniformCompletion.completeEquivSelf (α := S)) := (rfl)

/-- For a complete Hausdorff topological ring, the extension of the identity is a ring
isomorphism from the completion. -/
noncomputable def completeRingEquivSelf : UniformSpace.Completion S ≃+* S :=
  RingEquiv.ofBijective (extensionHom (RingHom.id S) continuous_id)
    (coe_extensionHom_id S ▸ (UniformCompletion.completeEquivSelf (α := S)).bijective)

/-- The isomorphism undoes the canonical inclusion: on an element of `S` regarded as an
element of the completion, it returns that element. -/
@[simp]
theorem completeRingEquivSelf_coe (a : S) :
    completeRingEquivSelf S (a : UniformSpace.Completion S) = a :=
  extensionHom_coe (RingHom.id S) continuous_id a

/-- The inverse isomorphism **is** the canonical inclusion: it sends an element of `S` to
itself, regarded as an element of the completion. -/
@[simp]
theorem completeRingEquivSelf_symm_apply (a : S) :
    (completeRingEquivSelf S).symm a = (a : UniformSpace.Completion S) :=
  (RingEquiv.symm_apply_eq _).mpr (completeRingEquivSelf_coe S a).symm

/-- The isomorphism **is** the uniform bijection `UniformCompletion.completeEquivSelf`, as a
function: both are `UniformSpace.Completion.extension id`. -/
theorem coe_completeRingEquivSelf :
    ⇑(completeRingEquivSelf S) = ⇑(UniformCompletion.completeEquivSelf (α := S)) :=
  coe_extensionHom_id S

/-- The inverse isomorphism **is** the canonical map into the completion, as a function. -/
theorem coe_completeRingEquivSelf_symm :
    ⇑(completeRingEquivSelf S).symm = ((↑) : S → UniformSpace.Completion S) :=
  funext (completeRingEquivSelf_symm_apply S)

/-- The isomorphism is uniformly continuous: it is the uniform bijection
`UniformCompletion.completeEquivSelf`. -/
theorem uniformContinuous_completeRingEquivSelf :
    UniformContinuous ⇑(completeRingEquivSelf S) :=
  coe_completeRingEquivSelf S ▸ (UniformCompletion.completeEquivSelf (α := S)).uniformContinuous

/-- The inverse isomorphism is uniformly continuous: it is the canonical map into the
completion. -/
theorem uniformContinuous_completeRingEquivSelf_symm :
    UniformContinuous ⇑(completeRingEquivSelf S).symm :=
  coe_completeRingEquivSelf_symm S ▸ uniformContinuous_coe S

section Algebra

variable (R : Type*) [CommSemiring R] [Algebra R S] [UniformContinuousConstSMul R S]

/-- For a complete Hausdorff topological `R`-algebra `S` whose scalar multiplication by `R` is
uniformly continuous (`UniformContinuousConstSMul R S`, which is what gives the completion its
`R`-algebra structure), the extension of the identity is an `R`-algebra equivalence from the
completion: `completeRingEquivSelf` is `R`-linear, since it fixes the image of `R`. -/
noncomputable def completeAlgEquivSelf : UniformSpace.Completion S ≃ₐ[R] S :=
  AlgEquiv.ofRingEquiv (f := completeRingEquivSelf S) fun r ↦ by
    rw [algebraMap_def]
    exact completeRingEquivSelf_coe S _

/-- The algebra equivalence has the same underlying map as the ring isomorphism, so `simp`
normalises the `R`-algebra bundling onto the ring one. -/
@[simp]
theorem coe_completeAlgEquivSelf :
    ⇑(completeAlgEquivSelf S R) = ⇑(completeRingEquivSelf S) := (rfl)

/-- The inverses agree too, so the two bundlings normalise together in both directions. -/
@[simp]
theorem coe_completeAlgEquivSelf_symm :
    ⇑(completeAlgEquivSelf S R).symm = ⇑(completeRingEquivSelf S).symm := (rfl)

end Algebra

end UniformSpace.Completion

section HomFromCompletion

open UniformSpace

namespace NonUnitalAlgHom

section FromCompletion

variable {R S E F : Type*} [Monoid R] [Monoid S] {φ : R →* S}
  [NonUnitalNonAssocRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [DistribMulAction R E] [UniformContinuousConstSMul R E]
  [NonUnitalNonAssocRing F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousMul F]
  [DistribMulAction S F] [ContinuousConstSMul S F] [T0Space F] [CompleteSpace F]

/-- Extend a continuous semilinear nonunital algebra homomorphism `f : E →ₛₙₐ[φ] F` into a
complete separated target to the completion `UniformSpace.Completion E →ₛₙₐ[φ] F`. -/
noncomputable def fromCompletion (f : E →ₛₙₐ[φ] F) (hf : Continuous f) :
    Completion E →ₛₙₐ[φ] F where
  __ := f.toAddMonoidHom.extension hf
  map_smul' c x := Completion.induction_on x
    (isClosed_eq ((AddMonoidHom.continuous_extension f.toAddMonoidHom hf).comp
        (continuous_const_smul c))
      ((continuous_const_smul (φ c)).comp
        (AddMonoidHom.continuous_extension f.toAddMonoidHom hf)))
    fun a ↦ by
      simp only [AddMonoidHom.toFun_eq_coe, ← Completion.coe_smul,
        AddMonoidHom.extension_coe f.toAddMonoidHom hf]
      exact map_smulₛₗ f c a
  map_mul' x y := Completion.extension_mul
    (uniformContinuous_addMonoidHom_of_continuous (f := f.toAddMonoidHom) hf) (map_mul f) x y

/-- As a function, `f.fromCompletion hf` is `UniformSpace.Completion.extension f`. -/
theorem coe_fromCompletion (f : E →ₛₙₐ[φ] F) (hf : Continuous f) :
    ⇑(f.fromCompletion hf) = Completion.extension f :=
  (rfl)

/-- On `E`, the extension of `f` to the completion agrees with `f`. -/
@[simp]
theorem fromCompletion_apply_coe (f : E →ₛₙₐ[φ] F) (hf : Continuous f) (x : E) :
    f.fromCompletion hf x = f x :=
  f.toAddMonoidHom.extension_coe hf x

/-- Extending a continuous semilinear nonunital algebra homomorphism to the completion yields a
continuous homomorphism. -/
@[fun_prop, continuity]
theorem continuous_fromCompletion (f : E →ₛₙₐ[φ] F) (hf : Continuous f) :
    Continuous (f.fromCompletion hf) :=
  AddMonoidHom.continuous_extension (f := f.toAddMonoidHom) hf

/-- Any continuous semilinear nonunital algebra homomorphism out of `Completion E` agreeing with `f`
on `E` equals `f.fromCompletion hf`. -/
theorem fromCompletion_unique (f : E →ₛₙₐ[φ] F) (hf : Continuous f)
    (g : Completion E →ₛₙₐ[φ] F) (hg : Continuous g) (h : ∀ x : E, f x = g x) :
    f.fromCompletion hf = g :=
  DFunLike.coe_injective <| (coe_fromCompletion f hf).trans <|
    Completion.extension_unique
      (uniformContinuous_addMonoidHom_of_continuous (f := f.toAddMonoidHom) hf)
      (uniformContinuous_addMonoidHom_of_continuous (f := g.toAddMonoidHom) hg) h

end FromCompletion

end NonUnitalAlgHom

namespace NonUnitalStarAlgHom

section FromCompletion

variable {R E F : Type*} [Monoid R]
  [NonUnitalNonAssocRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [StarAddMonoid E] [ContinuousStar E] [DistribMulAction R E] [UniformContinuousConstSMul R E]
  [NonUnitalNonAssocRing F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousMul F]
  [Star F] [ContinuousStar F] [DistribMulAction R F] [ContinuousConstSMul R F]
  [T0Space F] [CompleteSpace F]

/-- Extend a continuous nonunital `⋆`-algebra homomorphism `f : E →⋆ₙₐ[R] F` into a complete
separated target to the completion `UniformSpace.Completion E →⋆ₙₐ[R] F`. -/
noncomputable def fromCompletion (f : E →⋆ₙₐ[R] F) (hf : Continuous f) :
    Completion E →⋆ₙₐ[R] F where
  __ := f.toNonUnitalAlgHom.fromCompletion hf
  map_star' x :=
    Completion.extension_star TauCeti.uniformContinuous_star
      (uniformContinuous_addMonoidHom_of_continuous (f := f.toAddMonoidHom) hf) (map_star f) x

/-- The underlying nonunital algebra homomorphism of `f.fromCompletion hf` is the completion
extension of `f.toNonUnitalAlgHom`. -/
@[simp]
theorem toNonUnitalAlgHom_fromCompletion (f : E →⋆ₙₐ[R] F) (hf : Continuous f) :
    (f.fromCompletion hf).toNonUnitalAlgHom = f.toNonUnitalAlgHom.fromCompletion hf :=
  (rfl)

/-- As a function, `f.fromCompletion hf` is `UniformSpace.Completion.extension f`. -/
theorem coe_fromCompletion (f : E →⋆ₙₐ[R] F) (hf : Continuous f) :
    ⇑(f.fromCompletion hf) = Completion.extension f :=
  f.toNonUnitalAlgHom.coe_fromCompletion hf

/-- On `E`, the extension of `f` to the completion agrees with `f`. -/
@[simp]
theorem fromCompletion_apply_coe (f : E →⋆ₙₐ[R] F) (hf : Continuous f) (x : E) :
    f.fromCompletion hf x = f x :=
  f.toNonUnitalAlgHom.fromCompletion_apply_coe hf x

/-- Extending a continuous nonunital `⋆`-algebra homomorphism to the completion yields a continuous
homomorphism. -/
@[fun_prop, continuity]
theorem continuous_fromCompletion (f : E →⋆ₙₐ[R] F) (hf : Continuous f) :
    Continuous (f.fromCompletion hf) :=
  f.toNonUnitalAlgHom.continuous_fromCompletion hf

/-- Any continuous nonunital `⋆`-algebra homomorphism out of `Completion E` agreeing with `f` on
`E` equals `f.fromCompletion hf`. -/
theorem fromCompletion_unique (f : E →⋆ₙₐ[R] F) (hf : Continuous f)
    (g : Completion E →⋆ₙₐ[R] F) (hg : Continuous g) (h : ∀ x : E, f x = g x) :
    f.fromCompletion hf = g :=
  DFunLike.coe_injective <| congr_arg (DFunLike.coe : (Completion E →ₙₐ[R] F) → _) <|
    (f.toNonUnitalAlgHom_fromCompletion hf).trans <|
      f.toNonUnitalAlgHom.fromCompletion_unique hf g.toNonUnitalAlgHom hg h

end FromCompletion

end NonUnitalStarAlgHom

namespace StarAlgHom

section FromCompletion

variable {R E D : Type*} [CommSemiring R]
  [Ring E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [Algebra R E] [UniformContinuousConstSMul R E] [StarRing E] [ContinuousStar E]
  [Ring D] [UniformSpace D] [IsUniformAddGroup D] [ContinuousMul D]
  [Algebra R D] [ContinuousConstSMul R D] [Star D] [ContinuousStar D]
  [T0Space D] [CompleteSpace D]

/-- Extend a continuous unital `⋆`-homomorphism `φ : E →⋆ₐ[R] D` into a complete separated
target to the completion `UniformSpace.Completion E →⋆ₐ[R] D`. -/
noncomputable def fromCompletion (φ : E →⋆ₐ[R] D) (hφ : Continuous φ) :
    Completion E →⋆ₐ[R] D where
  toFun := φ.toNonUnitalStarAlgHom.fromCompletion hφ
  map_one' := by
    rw [← Completion.coe_one]
    exact (φ.toNonUnitalStarAlgHom.fromCompletion_apply_coe hφ 1).trans (map_one φ)
  map_mul' := map_mul (φ.toNonUnitalStarAlgHom.fromCompletion hφ)
  map_zero' := map_zero (φ.toNonUnitalStarAlgHom.fromCompletion hφ)
  map_add' := map_add (φ.toNonUnitalStarAlgHom.fromCompletion hφ)
  commutes' r := by
    rw [Completion.algebraMap_def]
    exact (φ.toNonUnitalStarAlgHom.fromCompletion_apply_coe hφ _).trans (AlgHomClass.commutes φ r)
  map_star' := map_star (φ.toNonUnitalStarAlgHom.fromCompletion hφ)

/-- The underlying nonunital `⋆`-algebra homomorphism of `φ.fromCompletion hφ` is the completion
extension of `φ.toNonUnitalStarAlgHom`. -/
@[simp]
theorem toNonUnitalStarAlgHom_fromCompletion (φ : E →⋆ₐ[R] D) (hφ : Continuous φ) :
    (φ.fromCompletion hφ).toNonUnitalStarAlgHom = φ.toNonUnitalStarAlgHom.fromCompletion hφ :=
  (rfl)

/-- On `E`, the extension of `φ` to the completion agrees with `φ`. -/
@[simp]
theorem fromCompletion_apply_coe (φ : E →⋆ₐ[R] D) (hφ : Continuous φ) (x : E) :
    φ.fromCompletion hφ x = φ x :=
  φ.toNonUnitalStarAlgHom.fromCompletion_apply_coe hφ x

/-- Extending a continuous unital `⋆`-homomorphism to the completion yields a continuous
homomorphism. -/
@[fun_prop, continuity]
theorem continuous_fromCompletion (φ : E →⋆ₐ[R] D) (hφ : Continuous φ) :
    Continuous (φ.fromCompletion hφ) :=
  φ.toNonUnitalStarAlgHom.continuous_fromCompletion hφ

/-- Any continuous unital `⋆`-homomorphism out of `Completion E` agreeing with `φ` on `E` equals
`φ.fromCompletion hφ`. -/
theorem fromCompletion_unique (φ : E →⋆ₐ[R] D) (hφ : Continuous φ)
    (ψ : Completion E →⋆ₐ[R] D) (hψ : Continuous ψ) (h : ∀ x : E, φ x = ψ x) :
    φ.fromCompletion hφ = ψ :=
  DFunLike.coe_injective <| congr_arg (DFunLike.coe : (Completion E →⋆ₙₐ[R] D) → _) <|
    (φ.toNonUnitalStarAlgHom_fromCompletion hφ).trans <|
      φ.toNonUnitalStarAlgHom.fromCompletion_unique hφ ψ.toNonUnitalStarAlgHom hψ h

end FromCompletion

end StarAlgHom

end HomFromCompletion

namespace TauCeti

/-- Two completion ring homomorphisms are heterogeneously equal when their source and target
uniformities agree and the first map satisfies the characterization that uniquely determines the
second. The rings being completed need not be commutative, and the fixed source of the structure
maps need only be a nonassociative semiring. -/
theorem completionRingHom_heq_of_uniformSpace_eq
    {A S S' : Type*} [NonAssocSemiring A] [Ring S] [Ring S']
    {u₁ u₂ : UniformSpace S} (hu : u₂ = u₁) {v₁ v₂ : UniformSpace S'} (hv : v₂ = v₁)
    (g₁ : @IsUniformAddGroup S u₁ _) (g₂ : @IsUniformAddGroup S u₂ _)
    (t₁ : @IsTopologicalRing S u₁.toTopologicalSpace _)
    (t₂ : @IsTopologicalRing S u₂.toTopologicalSpace _)
    (g₁' : @IsUniformAddGroup S' v₁ _) (g₂' : @IsUniformAddGroup S' v₂ _)
    (t₁' : @IsTopologicalRing S' v₁.toTopologicalSpace _)
    (t₂' : @IsTopologicalRing S' v₂.toTopologicalSpace _) :
    let B₁ := @UniformSpace.Completion S u₁
    let B₂ := @UniformSpace.Completion S u₂
    let C₁ := @UniformSpace.Completion S' v₁
    let C₂ := @UniformSpace.Completion S' v₂
    let b₁ := @UniformSpace.Completion.ring S _ u₁ t₁ g₁
    let b₂ := @UniformSpace.Completion.ring S _ u₂ t₂ g₂
    let c₁ := @UniformSpace.Completion.ring S' _ v₁ t₁' g₁'
    let c₂ := @UniformSpace.Completion.ring S' _ v₂ t₂' g₂'
    ∀ (f₂ : @RingHom B₂ C₂ b₂.toNonAssocSemiring c₂.toNonAssocSemiring)
      (f₁ : @RingHom B₁ C₁ b₁.toNonAssocSemiring c₁.toNonAssocSemiring)
      (a₂ : @RingHom A B₂ _ b₂.toNonAssocSemiring)
      (a₁ : @RingHom A B₁ _ b₁.toNonAssocSemiring)
      (d₂ : @RingHom A C₂ _ c₂.toNonAssocSemiring)
      (d₁ : @RingHom A C₁ _ c₁.toNonAssocSemiring),
      @Continuous B₂ C₂ (@UniformSpace.Completion.uniformSpace S u₂).toTopologicalSpace
        (@UniformSpace.Completion.uniformSpace S' v₂).toTopologicalSpace f₂ →
      HEq a₂ a₁ → HEq d₂ d₁ → f₂.comp a₂ = d₂ →
      (∀ f : @RingHom B₁ C₁ b₁.toNonAssocSemiring c₁.toNonAssocSemiring,
        @Continuous B₁ C₁
          (@UniformSpace.Completion.uniformSpace S u₁).toTopologicalSpace
          (@UniformSpace.Completion.uniformSpace S' v₁).toTopologicalSpace f →
        f.comp a₁ = d₁ → f = f₁) →
      HEq f₂ f₁ := by
  subst hu
  subst hv
  dsimp only
  intro f₂ f₁ a₂ a₁ d₂ d₁ hf₂ ha hd hcomp₂ huniq
  apply heq_of_eq
  apply huniq f₂ hf₂
  rw [← eq_of_heq ha, hcomp₂, eq_of_heq hd]

/-- Flatness passes across a heterogeneous equality between ring homomorphisms of completions
whose source and target uniformities agree. -/
theorem ringHom_flat_of_completion_heq
    {S S' : Type*} [CommRing S] [CommRing S']
    {u₁ u₂ : UniformSpace S} (hu : u₂ = u₁) {v₁ v₂ : UniformSpace S'} (hv : v₂ = v₁)
    (g₁ : @IsUniformAddGroup S u₁ _) (g₂ : @IsUniformAddGroup S u₂ _)
    (t₁ : @IsTopologicalRing S u₁.toTopologicalSpace _)
    (t₂ : @IsTopologicalRing S u₂.toTopologicalSpace _)
    (g₁' : @IsUniformAddGroup S' v₁ _) (g₂' : @IsUniformAddGroup S' v₂ _)
    (t₁' : @IsTopologicalRing S' v₁.toTopologicalSpace _)
    (t₂' : @IsTopologicalRing S' v₂.toTopologicalSpace _) :
    let R₁ := @UniformSpace.Completion S u₁
    let R₂ := @UniformSpace.Completion S u₂
    let B₁ := @UniformSpace.Completion S' v₁
    let B₂ := @UniformSpace.Completion S' v₂
    let r₁ := @UniformSpace.Completion.commRing S _ u₁ g₁ t₁
    let r₂ := @UniformSpace.Completion.commRing S _ u₂ g₂ t₂
    let b₁ := @UniformSpace.Completion.commRing S' _ v₁ g₁' t₁'
    let b₂ := @UniformSpace.Completion.commRing S' _ v₂ g₂' t₂'
    ∀ (f₂ : @RingHom R₂ B₂ r₂.toNonAssocSemiring b₂.toNonAssocSemiring)
      (f₁ : @RingHom R₁ B₁ r₁.toNonAssocSemiring b₁.toNonAssocSemiring),
      HEq f₂ f₁ → @RingHom.Flat R₂ B₂ r₂ b₂ f₂ →
        @RingHom.Flat R₁ B₁ r₁ b₁ f₁ := by
  subst hu
  subst hv
  -- With both uniformities identified, the completion ring structures also agree.
  exact fun _ _ hf hflat ↦ hf.eq ▸ hflat

/-- Flatness of a ring homomorphism from `A` into a completion passes across a heterogeneous
equality with a ring homomorphism into the completion for an equal uniformity. This is the
fixed-source form of `TauCeti.ringHom_flat_of_completion_heq`: `A` keeps its ring structure, and
only the uniformity of `S`, hence its completion, varies. For instance, it compares the canonical
maps from `A` into two completions of a localisation `S` whose uniformities agree. -/
theorem ringHom_flat_of_heq_of_uniformSpace_eq {A S : Type*} [CommRing A] [CommRing S]
    {u₁ u₂ : UniformSpace S} (hu : u₂ = u₁) (g₁ : @IsUniformAddGroup S u₁ _)
    (g₂ : @IsUniformAddGroup S u₂ _) (t₁ : @IsTopologicalRing S u₁.toTopologicalSpace _)
    (t₂ : @IsTopologicalRing S u₂.toTopologicalSpace _) :
    let B₁ := @UniformSpace.Completion S u₁
    let B₂ := @UniformSpace.Completion S u₂
    let b₁ := @UniformSpace.Completion.commRing S _ u₁ g₁ t₁
    let b₂ := @UniformSpace.Completion.commRing S _ u₂ g₂ t₂
    ∀ (f₂ : @RingHom A B₂ _ b₂.toNonAssocSemiring) (f₁ : @RingHom A B₁ _ b₁.toNonAssocSemiring),
      HEq f₂ f₁ → @RingHom.Flat A B₂ _ b₂ f₂ → @RingHom.Flat A B₁ _ b₁ f₁ := by
  subst hu
  -- with the uniformities identified, both completions carry the same ring structure
  exact fun _ _ hf hflat ↦ hf.eq ▸ hflat

end TauCeti
