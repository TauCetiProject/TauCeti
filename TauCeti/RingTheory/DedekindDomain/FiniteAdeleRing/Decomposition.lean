/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.RestrictedProduct.Away.Glue
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Constructions.Pi

/-!
# The finite adele ring split along a finite set of places

Let `R` be a Dedekind domain with fraction field `K` and let `S` be a set of height one primes of
`R`. The finite adele ring away from `S`, `𝔸_{K,f}^S`, is the restricted product of the
completions `K_v` with respect to the local integers `𝒪_v` over the primes `v ∉ S`. It is a
topological `K`-algebra, and forgetting the coordinates at `S` is a continuous `K`-algebra map
`𝔸_{K,f} → 𝔸_{K,f}^S`.

For a finite set `S`, the finite adele ring is the product of the completions at `S` and the
finite adele ring away from `S`:
`𝔸_{K,f} ≃ (∏_{v ∈ S} K_v) × 𝔸_{K,f}^S`, an isomorphism of topological `K`-algebras that is
coordinatewise the identity. It is the additive away decomposition `TauCeti.addAwayDecomposition`
of the restricted product, which is multiplicative and `K`-linear because it does not change any
coordinate, and whose inverse is continuous because the local integers are open.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.Away R K S`: the finite adele ring away from `S`.
* `IsDedekindDomain.FiniteAdeleRing.restrictAway K S`: the continuous `K`-algebra map
  `𝔸_{K,f} → 𝔸_{K,f}^S` forgetting the coordinates at `S`.
* `IsDedekindDomain.FiniteAdeleRing.glueAway a b`: for any set `S`, the finite adele with the
  coordinates of `a` at the places of `S` and those of `b : 𝔸_{K,f}^S` at the other places. For
  fixed `a` it is a continuous section of `restrictAway K S`.
* `IsDedekindDomain.FiniteAdeleRing.Away.integers`: the open subring integral at every place
  outside `S`.
* `IsDedekindDomain.FiniteAdeleRing.Away.integersSubalgebra`: the same subring, as a subalgebra
  over the `S'`-integers for `S' ⊆ S`.
* `IsDedekindDomain.FiniteAdeleRing.awayEquiv R K hS`: the isomorphism of topological
  `K`-algebras `𝔸_{K,f} ≃ (∏_{v ∈ S} K_v) × 𝔸_{K,f}^S` for a finite set `S`.
* `IsDedekindDomain.FiniteAdeleRing.extendByZero hS`: extension by zero `𝔸_{K,f}^S → 𝔸_{K,f}`,
  the additive section `y ↦ (awayEquiv R K hS).symm (0, y)` of `restrictAway K S`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegers K S`: the integers `∏_{v ∈ S} 𝒪_v` of
  `∏_{v ∈ S} K_v`.
* `IsDedekindDomain.FiniteAdeleRing.restrictAt K S`: the restriction `𝔸_{K,f} → ∏_{v ∈ S} K_v`,
  for any set `S`, and `IsDedekindDomain.FiniteAdeleRing.extendByZeroAt hS` its additive section
  `y ↦ (awayEquiv R K hS).symm (y, 0)` for finite `S`.
* `IsDedekindDomain.FiniteAdeleRing.extendByOneUnits hS`: the finite idele with given components
  at the places of a finite set `S` and `1` elsewhere.
* `IsDedekindDomain.FiniteAdeleRing.extendByOneIntegralUnits K S`: extension of local integral
  units by one to an integral adelic unit, for an arbitrary set `S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.Away.isOpen_integers`,
  `IsDedekindDomain.FiniteAdeleRing.Away.isCompact_integers`: the integers of `𝔸_{K,f}^S` are open,
  and compact when the local integers are.
* `IsDedekindDomain.FiniteAdeleRing.extendByOneUnits_mem_integralUnits`: if the components of `t`
  are units of the local integers, `extendByOneUnits hS t` is an everywhere-integral finite idele.
* `IsDedekindDomain.FiniteAdeleRing.extendByOneIntegralUnits_injective` and
  `continuous_extendByOneIntegralUnits`: extension of integral units is injective and continuous.
  For finite `S`, `unitsMap_extendByOneIntegralUnits_eq_extendByOneUnits` identifies its image
  in the finite ideles with the extension by `extendByOneUnits`.
* `IsDedekindDomain.FiniteAdeleRing.tendsto_range_extendByOneIntegralUnits`: for sets `S i` of
  places that eventually avoid each place, the extended units at `S i` shrink to `1`.

## References

`piIntegers`, `restrictAt` and `extendByZeroAt` play the roles of `New.evalPlaces` and
`New.adeleOfLocal` behind `New.Exchange.SplitTameChar.readsAt` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); here they come from the decomposition
`awayEquiv`. The coordinate lemmas for `extendByOneUnits` are adapted from the factorisation
`u = x · ext(u_S) · conj ext((conj u)_S)` in `New.Exchange.lineFinFactor_mul_finPart`, in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the same repository and commit.

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.2, p. 7.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum Filter
open scoped RestrictedProduct

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- The finite adele ring away from a set `S` of finite places, `𝔸_{K,f}^S`: the restricted
product of the completions `K_v` with respect to the local integers `𝒪_v` over the height one
primes `v ∉ S`. No finiteness of `S` is needed to form it. -/
@[expose] def Away : Type _ :=
  Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
    [v.val.adicCompletion K, v.val.adicCompletionIntegers K]

namespace Away

instance instCommRing : CommRing (Away R K S) := inferInstanceAs <| CommRing <|
  Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
    [v.val.adicCompletion K, v.val.adicCompletionIntegers K]

instance instTopologicalSpace : TopologicalSpace (Away R K S) := inferInstanceAs <|
  TopologicalSpace <|
    Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
      [v.val.adicCompletion K, v.val.adicCompletionIntegers K]

instance instIsTopologicalRing : IsTopologicalRing (Away R K S) :=
  haveI : Fact (∀ v : {v : HeightOneSpectrum R // v ∉ S},
      IsOpen (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  RestrictedProduct.isTopologicalRing fun v : {v : HeightOneSpectrum R // v ∉ S} ↦
    v.val.adicCompletion K

instance instDFunLike :
    DFunLike (Away R K S) {v : HeightOneSpectrum R // v ∉ S} fun v ↦ v.val.adicCompletion K where
  coe a := a.val
  coe_injective _ _ := Subtype.ext

variable {R K S}

@[ext]
theorem ext {a b : Away R K S} (h : ∀ v, a v = b v) : a = b :=
  Subtype.ext <| funext h

@[simp]
theorem one_apply (v : {v : HeightOneSpectrum R // v ∉ S}) : (1 : Away R K S) v = 1 :=
  (rfl)

@[simp]
theorem zero_apply (v : {v : HeightOneSpectrum R // v ∉ S}) : (0 : Away R K S) v = 0 :=
  (rfl)

@[simp]
theorem neg_apply (a : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) : (-a) v = -a v :=
  (rfl)

@[simp]
theorem add_apply (a b : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (a + b) v = a v + b v :=
  (rfl)

@[simp]
theorem sub_apply (a b : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (a - b) v = a v - b v :=
  (rfl)

@[simp]
theorem mul_apply (a b : Away R K S) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (a * b) v = a v * b v :=
  (rfl)

/-- The subring of finite adeles away from `S` integral at every place outside `S`. -/
def integers : Subring (Away R K S) where
  carrier := {x | ∀ v : (Sᶜ : Set (HeightOneSpectrum R)), x v ∈ v.val.adicCompletionIntegers K}
  zero_mem' := fun _ ↦ by simp
  one_mem' := fun _ ↦ by simp
  add_mem' hx hy v := by simpa only [add_apply] using add_mem (hx v) (hy v)
  mul_mem' hx hy v := by simpa only [mul_apply] using mul_mem (hx v) (hy v)
  neg_mem' hx v := by simpa only [neg_apply] using neg_mem (hx v)

/-- Integrality in the away ring means integrality in each of its local coordinates. -/
@[simp] theorem mem_integers {x : Away R K S} :
    x ∈ integers ↔ ∀ v : (Sᶜ : Set (HeightOneSpectrum R)), x v ∈ v.val.adicCompletionIntegers K :=
  Iff.rfl

/-- Integers in the away ring form an open subring for any omitted set `S`. -/
theorem isOpen_integers :
    IsOpen (↑(integers : Subring (Away R K S)) : Set (Away R K S)) :=
  RestrictedProduct.isOpen_forall_mem (fun _ ↦ Valued.isOpen_valuationSubring _)

instance instT2Space : T2Space (Away R K S) := inferInstanceAs <| T2Space <|
  Πʳ v : {v : HeightOneSpectrum R // v ∉ S},
    [v.val.adicCompletion K, v.val.adicCompletionIntegers K]

/-- The integers in the away ring are compact when every local integer ring is compact, for
instance for the ring of integers of a number field. -/
theorem isCompact_integers
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    IsCompact (↑(integers : Subring (Away R K S)) : Set (Away R K S)) := by
  have hrange : (↑(integers : Subring (Away R K S)) : Set (Away R K S)) =
      Set.range (RestrictedProduct.structureMap
        (fun v : {v : HeightOneSpectrum R // v ∉ S} ↦ v.val.adicCompletion K)
        (fun v ↦ (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K)))
        Filter.cofinite) := by
    ext x
    rw [RestrictedProduct.range_structureMap, SetLike.mem_coe, Away.mem_integers]
    exact ⟨fun h v ↦ h ⟨v.val, v.property⟩, fun h v ↦ h ⟨v.val, v.property⟩⟩
  rw [hrange]
  exact isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous

end Away

/-- Forgetting the coordinates at `S`, as a ring homomorphism. It is upgraded to the continuous
`K`-algebra map `restrictAway` once `Away R K S` carries its `K`-algebra structure. -/
def restrictAwayRingHom : FiniteAdeleRing R K →+* Away R K S :=
  RestrictedProduct.mapAlongRingHom (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (fun v : {v : HeightOneSpectrum R // v ∉ S} ↦ v.val.adicCompletion K) Subtype.val
    Subtype.val_injective.tendsto_cofinite (fun _ ↦ RingHom.id _) (.of_forall fun _ _ hx ↦ hx)

@[simp]
theorem restrictAwayRingHom_apply (x : FiniteAdeleRing R K)
    (v : {v : HeightOneSpectrum R // v ∉ S}) :
    restrictAwayRingHom R K S x v = x v :=
  (rfl)

/-- The finite adele ring away from `S` is a `K`-algebra through the diagonal embedding of `K`
followed by forgetting the coordinates at `S`. -/
instance Away.instAlgebra : Algebra K (Away R K S) :=
  ((restrictAwayRingHom R K S).comp (algebraMap K (FiniteAdeleRing R K))).toAlgebra

@[simp]
theorem Away.algebraMap_apply (x : K) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    algebraMap K (Away R K S) x v = (x : v.val.adicCompletion K) :=
  (rfl)

variable {R K S} in
/-- For `S' ⊆ S`, the integers of the finite adele ring away from `S` as a subalgebra over the
`S'`-integers: an `S'`-integer is integral at every place outside `S`. This is the away analogue of
`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubalgebra`. -/
def Away.integersSubalgebra {S' : Set (HeightOneSpectrum R)} (h : S' ⊆ S) :
    Subalgebra (S'.integer K) (Away R K S) where
  toSubsemiring := Away.integers.toSubsemiring
  algebraMap_mem' x := Away.mem_integers.2 fun v ↦ by
    rw [IsScalarTower.algebraMap_apply (S'.integer K) K (Away R K S), Away.algebraMap_apply]
    exact (algebraMap_mem_adicCompletionIntegers_iff _ _).2
      (x.property v.val fun hv ↦ v.property (h hv))

variable {R K S} in
/-- Membership in `Away.integersSubalgebra` is membership in the integers of the away ring. -/
@[simp]
theorem Away.mem_integersSubalgebra {S' : Set (HeightOneSpectrum R)} (h : S' ⊆ S)
    {x : Away R K S} : x ∈ Away.integersSubalgebra h ↔ x ∈ Away.integers :=
  Iff.rfl

variable {R K S} in
/-- The underlying set of `Away.integersSubalgebra` is that of the integers of the away ring. -/
@[simp]
theorem Away.coe_integersSubalgebra {S' : Set (HeightOneSpectrum R)} (h : S' ⊆ S) :
    (Away.integersSubalgebra (K := K) h : Set (Away R K S)) =
      ↑(Away.integers : Subring (Away R K S)) :=
  (rfl)

variable {R} in
/-- Forgetting the coordinates at `S`: the continuous `K`-algebra map `𝔸_{K,f} → 𝔸_{K,f}^S`. -/
def restrictAway : FiniteAdeleRing R K →A[K] Away R K S where
  __ := restrictAwayRingHom R K S
  commutes' _ := (rfl)
  cont := RestrictedProduct.mapAlong_continuous (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (fun v : {v : HeightOneSpectrum R // v ∉ S} ↦ v.val.adicCompletion K) Subtype.val
    Subtype.val_injective.tendsto_cofinite (fun _ ↦ id) (.of_forall fun _ _ hx ↦ hx)
    fun _ ↦ continuous_id

variable {K S} in
@[simp]
theorem restrictAway_apply (x : FiniteAdeleRing R K) (v : {v : HeightOneSpectrum R // v ∉ S}) :
    restrictAway K S x v = x v :=
  (rfl)

variable {R K S} in
/-- The restriction of a finite adele to the places outside `S` is integral exactly when the
original adele is `S`-integral. -/
theorem restrictAway_mem_integers_iff {x : FiniteAdeleRing R K} :
    restrictAway K S x ∈ Away.integers ↔ x ∈ sIntegralAdeles R K S := by
  simp only [Away.mem_integers, restrictAway_apply, mem_sIntegralAdeles, Subtype.forall,
    Set.mem_compl_iff]

/-! ### Replacing the coordinates away from a set of places -/

section Glue

variable {R K S}

/-- The finite adele with the coordinates of `a` at the places of `S` and the coordinates of `b` at
the other places. No finiteness of `S` is needed. -/
def glueAway (a : FiniteAdeleRing R K) (b : Away R K S) : FiniteAdeleRing R K :=
  TauCeti.glueAway S a b

/-- At the places of `S`, the coordinates of `glueAway a b` are those of `a`. -/
@[simp]
theorem glueAway_apply_of_mem (a : FiniteAdeleRing R K) (b : Away R K S)
    {v : HeightOneSpectrum R} (hv : v ∈ S) : glueAway a b v = a v :=
  TauCeti.glueAway_apply_of_mem _ _ hv

/-- At the places outside `S`, the coordinates of `glueAway a b` are those of `b`. -/
@[simp]
theorem glueAway_apply_of_notMem (a : FiniteAdeleRing R K) (b : Away R K S)
    {v : HeightOneSpectrum R} (hv : v ∉ S) : glueAway a b v = b ⟨v, hv⟩ :=
  TauCeti.glueAway_apply_of_notMem _ _ hv

/-- The finite adele `glueAway a b` depends continuously on `b`. -/
@[fun_prop]
theorem continuous_glueAway (a : FiniteAdeleRing R K) : Continuous (glueAway (S := S) a) :=
  TauCeti.continuous_glueAway a

/-- Gluing is a section of the restriction to the places outside `S`. -/
@[simp]
theorem restrictAway_glueAway (a : FiniteAdeleRing R K) (b : Away R K S) :
    restrictAway K S (glueAway a b) = b :=
  Away.ext fun v ↦ by rw [restrictAway_apply, glueAway_apply_of_notMem _ _ v.property]

/-- Gluing a finite adele to its own restriction gives it back. -/
@[simp]
theorem glueAway_restrictAway (a : FiniteAdeleRing R K) :
    glueAway a (restrictAway K S a) = a :=
  FiniteAdeleRing.ext K fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

end Glue

/-! ### The splitting along a finite set of places -/

variable {S}

/-- The local integers `𝒪_v ⊆ K_v` as additive subgroups, the reference family of the restricted
product `𝔸_{K,f}`. -/
private abbrev integersAddSubgroup (v : HeightOneSpectrum R) : AddSubgroup (v.adicCompletion K) :=
  (v.adicCompletionIntegers K).toAddSubgroup

/-- The additive away decomposition of the restricted product `𝔸_{K,f}`. -/
private abbrev addDecomposition (hS : S.Finite) :=
  TauCeti.addAwayDecomposition S hS (integersAddSubgroup R K)

private theorem addDecomposition_fst (hS : S.Finite) (x : FiniteAdeleRing R K) (v : S) :
    (addDecomposition R K hS x).1 v = x v :=
  TauCeti.addAwayDecomposition_fst S hS (integersAddSubgroup R K) x v

private theorem addDecomposition_snd (hS : S.Finite) (x : FiniteAdeleRing R K)
    (v : {v : HeightOneSpectrum R // v ∉ S}) :
    (addDecomposition R K hS x).2 v = x v :=
  TauCeti.addAwayDecomposition_snd S hS (integersAddSubgroup R K) x v

/-- For a finite set `S` of finite places, the finite adele ring is the product of the completions
at `S` and the finite adele ring away from `S`, `𝔸_{K,f} ≃ (∏_{v ∈ S} K_v) × 𝔸_{K,f}^S`, as
topological `K`-algebras. Both directions are coordinatewise the identity: `x` goes to
`((x v)_{v ∈ S}, (x v)_{v ∉ S})`. -/
def awayEquiv (hS : S.Finite) :
    FiniteAdeleRing R K ≃A[K] (∀ v : S, v.val.adicCompletion K) × Away R K S where
  toAlgEquiv := AlgEquiv.ofCommutes
    { toFun x := addDecomposition R K hS x
      invFun y := (addDecomposition R K hS).symm y
      left_inv := (addDecomposition R K hS).left_inv
      right_inv := (addDecomposition R K hS).right_inv
      map_add' := (addDecomposition R K hS).map_add'
      -- `TauCeti.addAwayDecomposition` is stated for `TauCeti.RestrictedProductAddGroup`, of
      -- which `FiniteAdeleRing R K` and `Away R K S` are type synonyms, so `change` restates each
      -- component of the goal at the synonyms, where multiplication is coordinatewise
      -- (`FiniteAdeleRing.mul_apply`).
      map_mul' x y := by
        refine Prod.ext (funext fun v ↦ ?_) (Away.ext fun v ↦ ?_)
        · change (addDecomposition R K hS (x * y)).1 v =
            (addDecomposition R K hS x).1 v * (addDecomposition R K hS y).1 v
          simp only [addDecomposition_fst, FiniteAdeleRing.mul_apply]
        · change (addDecomposition R K hS (x * y)).2 v =
            (addDecomposition R K hS x).2 v * (addDecomposition R K hS y).2 v
          simp only [addDecomposition_snd, FiniteAdeleRing.mul_apply] }
    fun c ↦ by
      refine Prod.ext (funext fun v ↦ ?_) (Away.ext fun v ↦ ?_)
      · exact addDecomposition_fst R K hS (algebraMap K (FiniteAdeleRing R K) c) v
      · exact addDecomposition_snd R K hS (algebraMap K (FiniteAdeleRing R K) c) v
  continuous_toFun := TauCeti.continuous_addAwayDecomposition S hS (integersAddSubgroup R K)
  continuous_invFun := TauCeti.continuous_addAwayDecomposition_symm S hS
    (integersAddSubgroup R K) fun v _ ↦ Valued.isOpen_valuationSubring _

variable (hS : S.Finite)

/-- The component of `awayEquiv` at a place `v ∈ S` is the coordinate at `v`. -/
@[simp]
theorem awayEquiv_apply_fst (x : FiniteAdeleRing R K) (v : S) :
    (awayEquiv R K hS x).1 v = x v :=
  addDecomposition_fst R K hS x v

/-- The component of `awayEquiv` away from `S` is the restriction `restrictAway`. -/
@[simp]
theorem awayEquiv_apply_snd (x : FiniteAdeleRing R K) :
    (awayEquiv R K hS x).2 = restrictAway K S x :=
  Away.ext fun v ↦ addDecomposition_snd R K hS x v

@[simp]
theorem awayEquiv_symm_apply_of_mem (y : (∀ v : S, v.val.adicCompletion K) × Away R K S)
    (v : HeightOneSpectrum R) (hv : v ∈ S) :
    (awayEquiv R K hS).symm y v = y.1 ⟨v, hv⟩ :=
  TauCeti.addAwayDecomposition_symm_apply_of_mem S hS (integersAddSubgroup R K) y v hv

@[simp]
theorem awayEquiv_symm_apply_of_notMem (y : (∀ v : S, v.val.adicCompletion K) × Away R K S)
    (v : HeightOneSpectrum R) (hv : v ∉ S) :
    (awayEquiv R K hS).symm y v = y.2 ⟨v, hv⟩ :=
  TauCeti.addAwayDecomposition_symm_apply_of_notMem S hS (integersAddSubgroup R K) y v
    hv

variable {R K} in
/-- Extending by zero at the omitted places preserves and reflects integrality. -/
theorem awayEquiv_symm_zero_mem_integralAdeles_iff (x : Away R K S) :
    (awayEquiv R K hS).symm (0, x) ∈ integralAdeles R K ↔ x ∈ Away.integers := by
  rw [mem_integralAdeles, Away.mem_integers]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rcases v with ⟨v, hv⟩
    simpa only [awayEquiv_symm_apply_of_notMem _ _ hS _ _ hv] using h v
  · by_cases hv : v ∈ S
    · simp [hv]
    · simpa only [awayEquiv_symm_apply_of_notMem _ _ hS _ _ hv] using h ⟨v, hv⟩


section extendByZero

variable {R K}

/-- Extension by zero `𝔸_f^S → 𝔸_f`, `y ↦ (awayEquiv R K hS).symm (0, y)`, as an additive map. -/
noncomputable def extendByZero : Away R K S →+ FiniteAdeleRing R K :=
  AddMonoidHom.mk' (fun y ↦ (awayEquiv R K hS).symm (0, y)) fun y z ↦ by
    rw [← map_add, Prod.mk_add_mk, add_zero]

/-- `extendByZero hS` is the map `y ↦ (awayEquiv R K hS).symm (0, y)`. -/
theorem coe_extendByZero :
    ⇑(extendByZero (K := K) hS) = fun y ↦ (awayEquiv R K hS).symm (0, y) := by
  rw [extendByZero, AddMonoidHom.mk'_apply]

/-- The defining formula `extendByZero hS y = (awayEquiv R K hS).symm (0, y)`. -/
@[simp]
theorem extendByZero_apply (y : Away R K S) :
    extendByZero hS y = (awayEquiv R K hS).symm (0, y) := by
  rw [coe_extendByZero]

/-- Extension by zero is continuous. -/
@[fun_prop]
theorem continuous_extendByZero : Continuous (extendByZero (K := K) hS) := by
  rw [coe_extendByZero]
  fun_prop

/-- Extension by zero is a section of `restrictAway`. -/
theorem restrictAway_extendByZero (y : Away R K S) : restrictAway K S (extendByZero hS y) = y := by
  rw [extendByZero_apply, ← awayEquiv_apply_snd R K hS, ContinuousAlgEquiv.apply_symm_apply]

end extendByZero

section restrictAt

variable {R} (S)

/-- The integers `∏_{v ∈ S} 𝒪_v` of the product of the completions at a set `S` of places. -/
def piIntegers : Subring (∀ v : S, v.val.adicCompletion K) where
  carrier := {y | ∀ v, y v ∈ v.val.adicCompletionIntegers K}
  mul_mem' hy hz v := mul_mem (hy v) (hz v)
  one_mem' _ := one_mem _
  add_mem' hy hz v := add_mem (hy v) (hz v)
  zero_mem' _ := zero_mem _
  neg_mem' hy v := neg_mem (hy v)

variable {K S} in
/-- An element of `∏_{v ∈ S} K_v` lies in `∏_{v ∈ S} 𝒪_v` exactly when every component is
integral. -/
@[simp]
theorem mem_piIntegers {y : ∀ v : S, v.val.adicCompletion K} :
    y ∈ piIntegers K S ↔ ∀ v, y v ∈ v.val.adicCompletionIntegers K :=
  Iff.rfl

/-- `∏_{v ∈ S} 𝒪_v` is the product of the sets `𝒪_v`. -/
theorem coe_piIntegers_eq_pi : (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) =
    Set.univ.pi fun v : S ↦ (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K)) := by
  ext x
  simp

/-- The restriction `𝔸_f → ∏_{v ∈ S} K_v` to the components at a set `S` of places. -/
def restrictAt : FiniteAdeleRing R K →+* ∀ v : S, v.val.adicCompletion K :=
  RingHom.pi fun v ↦ RestrictedProduct.evalRingHom _ v.val

variable {K S} in
/-- The component of the restriction to `S` at `v ∈ S` is the component at `v`. -/
@[simp]
theorem restrictAt_apply (x : FiniteAdeleRing R K) (v : S) : restrictAt K S x v = x v :=
  (rfl)

/-- The restriction to a set of places is continuous. -/
@[fun_prop]
theorem continuous_restrictAt : Continuous (restrictAt K S) :=
  continuous_pi fun v ↦ RestrictedProduct.continuous_eval v.val

variable {K S}

/-- The first component of the decomposition `awayEquiv` along a finite set `S` is the
restriction to `S`. -/
theorem awayEquiv_apply_fst_eq_restrictAt (x : FiniteAdeleRing R K) :
    (awayEquiv R K hS x).1 = restrictAt K S x :=
  funext fun v ↦ awayEquiv_apply_fst R K hS x v

/-- Restricting `(awayEquiv R K hS).symm y` to the finite set `S` recovers the first component
of `y`. -/
@[simp]
theorem restrictAt_awayEquiv_symm
    (y : (∀ v : S, v.val.adicCompletion K) × Away R K S) :
    restrictAt K S ((awayEquiv R K hS).symm y) = y.1 := by
  rw [← awayEquiv_apply_fst_eq_restrictAt hS, ContinuousAlgEquiv.apply_symm_apply]

/-- Extension by zero `∏_{v ∈ S} K_v → 𝔸_f` from a finite set `S`,
`y ↦ (awayEquiv R K hS).symm (y, 0)`, as a non-unital ring homomorphism. -/
def extendByZeroAt : (∀ v : S, v.val.adicCompletion K) →ₙ+* FiniteAdeleRing R K where
  toFun y := (awayEquiv R K hS).symm (y, 0)
  map_mul' y z := by rw [← map_mul, Prod.mk_mul_mk, zero_mul]
  map_zero' := by rw [Prod.mk_zero_zero, map_zero]
  map_add' y z := by rw [← map_add, Prod.mk_add_mk, add_zero]

/-- The defining formula `extendByZeroAt hS y = (awayEquiv R K hS).symm (y, 0)`. -/
@[simp]
theorem extendByZeroAt_apply (y : ∀ v : S, v.val.adicCompletion K) :
    extendByZeroAt hS y = (awayEquiv R K hS).symm (y, 0) :=
  (rfl)

/-- At a place `v ∈ S`, the extension by zero of `y` has the component of `y`. -/
theorem extendByZeroAt_apply_of_mem (y : ∀ v : S, v.val.adicCompletion K)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    extendByZeroAt hS y v = y ⟨v, hv⟩ :=
  awayEquiv_symm_apply_of_mem R K hS _ v hv

/-- At a place `v ∉ S`, the extension by zero of `y` has component `0`. -/
theorem extendByZeroAt_apply_of_notMem (y : ∀ v : S, v.val.adicCompletion K)
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    extendByZeroAt hS y v = 0 :=
  awayEquiv_symm_apply_of_notMem R K hS _ v hv

/-- Extension by zero from `S` is continuous. -/
@[fun_prop]
theorem continuous_extendByZeroAt : Continuous (extendByZeroAt (K := K) hS) := by
  simp_rw [funext (extendByZeroAt_apply hS)]
  fun_prop

/-- Extension by zero from `S` is a section of `restrictAt`. -/
theorem restrictAt_extendByZeroAt (y : ∀ v : S, v.val.adicCompletion K) :
    restrictAt K S (extendByZeroAt hS y) = y :=
  restrictAt_awayEquiv_symm hS (y, 0)

/-- The finite idele with components `t` at the places of a finite set `S` and `1` elsewhere. -/
def extendByOneUnits : (∀ v : S, v.val.adicCompletion K)ˣ →* (FiniteAdeleRing R K)ˣ :=
  Units.map ((awayEquiv R K hS).symm.toAlgEquiv.toRingHom.toMonoidHom.comp (MonoidHom.inl _ _))

/-- The finite idele `extendByOneUnits hS t` is the finite adele with components `(t, 1)` in the
decomposition `awayEquiv`. -/
theorem coe_extendByOneUnits (t : (∀ v : S, v.val.adicCompletion K)ˣ) :
    (extendByOneUnits hS t : FiniteAdeleRing R K) =
      (awayEquiv R K hS).symm ((t : ∀ v : S, v.val.adicCompletion K), 1) :=
  (rfl)

/-- The finite idele `extendByOneUnits hS t` has component `t v` at a place `v ∈ S`. -/
@[simp]
theorem extendByOneUnits_apply_of_mem (t : (∀ v : S, v.val.adicCompletion K)ˣ)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    (extendByOneUnits hS t : FiniteAdeleRing R K) v =
      (t : ∀ v : S, v.val.adicCompletion K) ⟨v, hv⟩ := by
  rw [coe_extendByOneUnits, awayEquiv_symm_apply_of_mem R K hS _ v hv]

/-- The finite idele `extendByOneUnits hS t` has component `1` at a place `v ∉ S`. -/
@[simp]
theorem extendByOneUnits_apply_of_notMem (t : (∀ v : S, v.val.adicCompletion K)ˣ)
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (extendByOneUnits hS t : FiniteAdeleRing R K) v = 1 := by
  rw [coe_extendByOneUnits, awayEquiv_symm_apply_of_notMem R K hS _ v hv, Away.one_apply]

/-- Restricting `extendByOneUnits hS t` to `S` recovers `t`. -/
@[simp]
theorem restrictAt_extendByOneUnits (t : (∀ v : S, v.val.adicCompletion K)ˣ) :
    restrictAt K S (extendByOneUnits hS t : FiniteAdeleRing R K) = t :=
  funext fun v ↦ by rw [restrictAt_apply, extendByOneUnits_apply_of_mem hS t v.property]

/-- The coordinate of `extendByOneUnits hS t` at a place `v ∉ S` is `1`. -/
@[simp]
theorem unitsProj_extendByOneUnits_of_notMem (t : (∀ v : S, v.val.adicCompletion K)ˣ)
    {v : HeightOneSpectrum R} (hv : v ∉ S) : unitsProj K v (extendByOneUnits hS t) = 1 :=
  Units.ext (by rw [coe_unitsProj_apply, extendByOneUnits_apply_of_notMem hS t hv, Units.val_one])

/-- The coordinate of `extendByOneUnits hS t` at a place `v ∈ S` is the component of `t` at
`v`. -/
@[simp]
theorem unitsProj_extendByOneUnits_of_mem (t : (∀ v : S, v.val.adicCompletion K)ˣ)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    unitsProj K v (extendByOneUnits hS t) =
      Units.map (Pi.evalMonoidHom (fun w : S ↦ w.val.adicCompletion K) ⟨v, hv⟩) t :=
  Units.ext (by
    rw [coe_unitsProj_apply, extendByOneUnits_apply_of_mem hS t hv, Units.coe_map,
      Pi.evalMonoidHom_apply])

/-- If every component of `t` is a unit of the local integers, the finite idele
`extendByOneUnits hS t` is everywhere integral. -/
theorem extendByOneUnits_mem_integralUnits {t : (∀ v : S, v.val.adicCompletion K)ˣ}
    (ht : ∀ v : S, Valued.v ((t : ∀ v : S, v.val.adicCompletion K) v) = 1) :
    extendByOneUnits hS t ∈ integralUnits R K := by
  refine mem_integralUnits_iff.2 fun v ↦ ?_
  by_cases hv : v ∈ S
  · rw [extendByOneUnits_apply_of_mem hS t hv]
    exact ht ⟨v, hv⟩
  · rw [extendByOneUnits_apply_of_notMem hS t hv, map_one]

variable (K S) in
open scoped Classical in
/-- Extend a tuple of local integral units by one outside an arbitrary set of places. -/
def extendByOneIntegralUnits :
    (∀ v : S, (v.val.adicCompletionIntegers K)ˣ) →* (integralAdeles R K)ˣ :=
  (Units.map (integralAdelesEquivPi K).symm.toMonoidHom).comp <|
    MulEquiv.piUnits.symm.toMonoidHom.comp <| MonoidHom.pi fun v ↦
      if h : v ∈ S then
        Pi.evalMonoidHom (fun w : S ↦ (w.val.adicCompletionIntegers K)ˣ) ⟨v, h⟩
      else 1

/-- At a place in `S`, extension preserves the given component. -/
@[simp]
theorem extendByOneIntegralUnits_apply_of_mem (u : ∀ v : S, (v.val.adicCompletionIntegers K)ˣ)
    {v : HeightOneSpectrum R} (h : v ∈ S) :
    ((extendByOneIntegralUnits K S u).val : FiniteAdeleRing R K) v = (u ⟨v, h⟩).val.val := by
  rw [← coe_integralProj_apply]
  simp [extendByOneIntegralUnits, Units.coe_map, MulEquiv.val_piUnits_symm_apply, h]

/-- Outside `S`, the extended tuple has value one. -/
@[simp]
theorem extendByOneIntegralUnits_apply_of_notMem (u : ∀ v : S, (v.val.adicCompletionIntegers K)ˣ)
    {v : HeightOneSpectrum R} (h : v ∉ S) :
    ((extendByOneIntegralUnits K S u).val : FiniteAdeleRing R K) v = 1 := by
  rw [← coe_integralProj_apply]
  simp [extendByOneIntegralUnits, Units.coe_map, MulEquiv.val_piUnits_symm_apply, h]

/-- On a finite set the integral extension gives the usual finite idele. -/
theorem unitsMap_extendByOneIntegralUnits_eq_extendByOneUnits
    (u : ∀ v : S, (v.val.adicCompletionIntegers K)ˣ) :
    Units.map ((integralAdeles R K).val : integralAdeles R K →* FiniteAdeleRing R K)
      (extendByOneIntegralUnits K S u) =
      extendByOneUnits hS (MulEquiv.piUnits.symm fun v : S ↦
        Units.map (v.val.adicCompletionIntegers K).subtype (u v)) := by
  apply Units.ext
  ext1 v
  by_cases hv : v ∈ S
  · rw [extendByOneUnits_apply_of_mem _ _ hv]
    simp [MulEquiv.val_piUnits_symm_apply, Units.coe_map, hv]
  · rw [extendByOneUnits_apply_of_notMem _ _ hv]
    simp [Units.coe_map, hv]

/-- Extension by one distinguishes local integral unit tuples. -/
theorem extendByOneIntegralUnits_injective : Function.Injective (extendByOneIntegralUnits K S) := by
  intro u w h
  funext v
  apply Units.ext
  apply Subtype.ext
  rw [← extendByOneIntegralUnits_apply_of_mem u v.property, h,
    extendByOneIntegralUnits_apply_of_mem _ v.property]

/-- Extension by one is continuous as a map into the integral adeles. -/
private theorem continuous_val_extendByOneIntegralUnits :
    Continuous fun u ↦ (extendByOneIntegralUnits K S u).val := by
  simp only [extendByOneIntegralUnits, MonoidHom.comp_apply, Units.coe_map,
    MulEquiv.coe_toMonoidHom]
  apply continuous_integralAdelesEquivPi_symm.comp'
  refine continuous_pi fun v ↦ ?_
  simp only [MulEquiv.val_piUnits_symm_apply, MonoidHom.pi_apply]
  by_cases hv : v ∈ S <;> simp only [hv]
  · exact Units.continuous_val.comp (continuous_apply (⟨v, hv⟩ : S))
  · exact continuous_const

/-- Extension by one is continuous for the topology on integral adelic units. -/
@[continuity, fun_prop]
theorem continuous_extendByOneIntegralUnits : Continuous (extendByOneIntegralUnits K S) :=
  (extendByOneIntegralUnits K S).continuous_iff_continuous_val.mpr
    continuous_val_extendByOneIntegralUnits

open Filter Topology in
/-- **Local units at places that move away are small.** Let `S i` be sets of places such that each
place lies outside `S i` for almost all `i`. Then the integral adelic units that are `1` outside
`S i` lie in any given neighbourhood of `1` for almost all `i`. -/
theorem tendsto_range_extendByOneIntegralUnits {ι : Type*} {l : Filter ι}
    {S : ι → Set (HeightOneSpectrum R)} (hS : ∀ v, ∀ᶠ i in l, v ∉ S i) :
    Tendsto (fun i ↦ Set.range (extendByOneIntegralUnits K (S i))) l
      (𝓝 (1 : (integralAdeles R K)ˣ)).smallSets := by
  classical
  refine tendsto_smallSets_iff.2 fun U hU ↦ ?_
  have h : extendByOneIntegralUnits K (.univ : Set (HeightOneSpectrum R)) ⁻¹' U ∈ 𝓝 1 :=
    continuous_extendByOneIntegralUnits.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨I, hU'⟩ := TauCeti.exists_finset_forall_mem_of_mem_nhds h
  filter_upwards [(eventually_all_finset I).2 fun v _ ↦ hS v] with i hi
  rintro _ ⟨u, rfl⟩
  -- Extend `u` by `1` to a tuple `u'` indexed by all places.
  let u' (v : (.univ : Set (HeightOneSpectrum R))) : (v.val.adicCompletionIntegers K)ˣ :=
    if hv : v.val ∈ S i then u ⟨v, hv⟩ else 1
  have hu : extendByOneIntegralUnits K .univ u' = extendByOneIntegralUnits K (S i) u := by
    refine Units.ext (Subtype.ext (FiniteAdeleRing.ext K fun v ↦ ?_))
    rw [extendByOneIntegralUnits_apply_of_mem _ (Set.mem_univ v)]
    by_cases hv : v ∈ S i <;> simp [u', hv]
  rw [← hu]
  exact hU' u' fun v hv ↦ by simp [u', hi v hv]

end restrictAt

end IsDedekindDomain.FiniteAdeleRing
