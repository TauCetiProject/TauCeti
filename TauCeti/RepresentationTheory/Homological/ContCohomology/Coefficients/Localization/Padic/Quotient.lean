/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.ContinuousMapLattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.DirectedUnion

/-!
# Cohomology of the discrete quotient `W = V/T`

Let `G` be a compact group, `V` a topological `ℚ_p`-vector space with a continuous `G`-action
(an object of `TopRep ℤ_[p] G` whose underlying module is a `ℚ_p`-module), and `T ⊆ V` an open
`G`-stable `ℤ_p`-submodule, for instance a lattice. Then `W = V/T`, with the quotient topology,
is a discrete `p`-primary torsion `G`-module with continuous action: `T` is open, and it absorbs
`V` because `pⁿ → 0` in `ℚ_p`. Its `pⁿ`-torsion is `W[pⁿ] = p⁻ⁿT/T`, and

```text
Hⁱ(G, W) = colim_n Hⁱ(G, W[pⁿ]),
```

the colimit taken along the inclusions `W[pⁿ] ⊆ W[pⁿ⁺¹]`, because continuous cohomology of a
compact group commutes with directed unions of smooth discrete coefficients.

Multiplication by `pⁿ` identifies `W[pⁿ]` with `T/pⁿT`: the map `t ↦ p⁻ⁿ t mod T` is an
isomorphism of representations `T/pⁿT ≅ W[pⁿ]`, and under these isomorphisms the inclusion
`W[pⁿ] ⊆ W[pⁿ⁺¹]` becomes the map `T/pⁿT → T/pⁿ⁺¹T` induced by multiplication by `p`. Thus `W` is
a colimit of the finite-level quotients `T/pⁿT`, along multiplication by `p`.

## Main results

* `TopRep.exists_pow_smul_eq_zero_quotient`: every element of `V/T` is killed by a power of `p`.
* `TopRep.isColimitContinuousCohomologyQuotientPowTorsionBy`: `Hⁱ(G, V/T)` is the colimit of the
  `Hⁱ(G, (V/T)[pⁿ])`.
* `TopRep.quotientPowSMulTopIso`: the isomorphism of representations `T/pⁿT ≅ (V/T)[pⁿ]`,
  `t ↦ p⁻ⁿ t` (`TopRep.coe_quotientPowSMulTopIso_hom_apply_mk`), with inverse `v ↦ pⁿ v`
  (`TopRep.quotientPowSMulTopIso_inv_hom_apply_mk`).
* `TopRep.subrepresentationDiagram_map_quotientPowSMulTopIso_hom_apply_mk`: under these isomorphisms
  the inclusion `(V/T)[pⁿ] ⊆ (V/T)[pⁿ⁺¹]` is multiplication by `p`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press (2000),
  Chapter I, §2, Example 2.1.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.5.1).
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped Pointwise

universe u

namespace TopRep

open _root_.ContinuousCohomology TauCeti TauCeti.SmoothDiscreteTopRep

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] (X : TopRep.{u} ℤ_[p] G)
  (T : Submodule ℤ_[p] X.V) (hT : ∀ g x, x ∈ T → X.ρ g x ∈ T)

/-- The representation `T/pⁿT`, with the quotient topology, which is discrete when `T` is open in a
topological `ℚ_[p]`-module (`TauCeti.isOpen_padicInt_pow_smul_top`). -/
noncomputable abbrev quotientPowSMulTop (n : ℕ) : TopRep ℤ_[p] G :=
  quotient (subrepresentation X T hT) ((p : ℤ_[p]) ^ n • ⊤) fun g _ ht ↦
    (subrepresentation X T hT).ρ.toRepresentation.smul_top_le_comap_smul_top _ g ht

variable [Module ℚ_[p] X.V] [IsScalarTower ℤ_[p] ℚ_[p] X.V]

variable (hTo : IsOpen (T : Set X.V))

include hTo in
/-- **`V/T` is `p`-primary torsion.** For an open `ℤ_[p]`-submodule `T` of a topological
`ℚ_[p]`-module `V`, every element of `V/T` is killed by a power of `p`. -/
theorem exists_pow_smul_eq_zero_quotient [ContinuousSMul ℚ_[p] X.V] (w : (quotient X T hT).V) :
    ∃ n : ℕ, (p : ℤ_[p]) ^ n • w = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective T w
  obtain ⟨n, hn⟩ := exists_padicInt_pow_smul_mem hTo v
  exact ⟨n, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hn⟩

variable [TopologicalSpace G] (hρ : ∀ v : X.V, Continuous fun g : G ↦ X.ρ g v)

/-- **Cohomology of the discrete quotient `V/T`.** Let `G` be a compact group acting on a
topological `ℚ_[p]`-module `V` with continuous orbit maps, and `T` an open `G`-stable
`ℤ_[p]`-submodule. In every degree `n`, the coefficient maps of the inclusions exhibit
`Hⁿ(G, V/T)` as the colimit of the `Hⁿ(G, (V/T)[pᵏ])` over `k`. -/
noncomputable def isColimitContinuousCohomologyQuotientPowTorsionBy [ContinuousSMul ℚ_[p] X.V]
    [IsTopologicalGroup G] [CompactSpace G] (n : ℕ) :
    IsColimit ((smoothDiscreteι ℤ_[p] G ⋙
        ContinuousCohomology.continuousCohomologyFunctor ℤ_[p] G n).mapCocone
      (subrepresentationCocone (quotientSmoothDiscrete X T hT hTo hρ)
        (powTorsionBy (quotientSmoothDiscrete X T hT hTo hρ) (p : ℤ_[p])))) :=
  isColimitContinuousCohomologyPowTorsionBy _ _ (exists_pow_smul_eq_zero_quotient X T hT hTo) n

/-! ### The isomorphism `T/pⁿT ≅ (V/T)[pⁿ]` -/

omit [TopologicalSpace G] in
/-- Multiplication by `pⁿ` is bijective on the `ℚ_[p]`-module `V`. -/
private theorem bijective_pow_smul (n : ℕ) :
    Function.Bijective fun v : X.V ↦ (p : ℤ_[p]) ^ n • v := by
  simp only [padicInt_pow_smul_eq_padic_pow_smul]
  exact MulAction.bijective (β := X.V) (Units.mk0 ((p : ℚ_[p]) ^ n) (pow_ne_zero _ (NeZero.ne _)))

omit [Module ℚ_[p] X.V] [IsScalarTower ℤ_[p] ℚ_[p] X.V] in
/-- The `pⁿ`-torsion subrepresentation of `V/T` has underlying submodule `(V/T)[pⁿ]`. -/
private theorem torsionBy_eq_powTorsionBy (n : ℕ) :
    Submodule.torsionBy ℤ_[p] (X.V ⧸ T) ((p : ℤ_[p]) ^ n) =
      (powTorsionBy (quotientSmoothDiscrete X T hT hTo hρ) (p : ℤ_[p]) n).toSubmodule :=
  Submodule.ext fun _ ↦ (Submodule.mem_torsionBy_iff _ _).trans
    (mem_powTorsionBy (X := quotientSmoothDiscrete X T hT hTo hρ)).symm

/-- The linear equivalence `T/pⁿT ≃ (V/T)[pⁿ]`: the inverse of the connecting isomorphism
`TauCeti.torsionByδEquiv` of `0 → T → V → V/T → 0`, as `pⁿ` acts bijectively on `V`. -/
private noncomputable def quotientPowSMulTopLinearEquiv (n : ℕ) :
    (quotientPowSMulTop X T hT n).V ≃ₗ[ℤ_[p]]
      (powTorsionBy (quotientSmoothDiscrete X T hT hTo hρ) (p : ℤ_[p]) n).toSubmodule :=
  (torsionByδEquiv _ (LinearMap.exact_subtype_mkQ T) T.injective_subtype T.mkQ_surjective
    (bijective_pow_smul X n)).symm.trans (.ofEq _ _ (torsionBy_eq_powTorsionBy X T hT hTo hρ n))

private theorem coe_quotientPowSMulTopLinearEquiv_mk (n : ℕ) (t : T) :
    (quotientPowSMulTopLinearEquiv X T hT hTo hρ n (Submodule.Quotient.mk t) : X.V ⧸ T) =
      Submodule.Quotient.mk (((p : ℚ_[p]) ^ n)⁻¹ • (t : X.V)) := by
  have hp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hx : (Submodule.Quotient.mk (((p : ℚ_[p]) ^ n)⁻¹ • (t : X.V)) : X.V ⧸ T) ∈
      Submodule.torsionBy ℤ_[p] (X.V ⧸ T) ((p : ℤ_[p]) ^ n) := by
    rw [Submodule.mem_torsionBy_iff, ← Submodule.Quotient.mk_smul,
      padicInt_pow_smul_eq_padic_pow_smul, smul_inv_smul₀ hp, Submodule.Quotient.mk_eq_zero]
    exact t.property
  -- `p⁻ⁿ t ∈ V` lifts the class of `p⁻ⁿ t`, and its `pⁿ`-multiple is `t ∈ T`
  rw [quotientPowSMulTopLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  refine congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 ?_ :
    _ = (⟨_, hx⟩ : Submodule.torsionBy ℤ_[p] (X.V ⧸ T) ((p : ℤ_[p]) ^ n)))
  rw [torsionByδEquiv_apply, torsionByδ_eq _ _ _ ⟨_, hx⟩ rfl (z := t)]
  rw [Submodule.subtype_apply, padicInt_pow_smul_eq_padic_pow_smul, smul_inv_smul₀ hp]

/-- The equivalence `T/pⁿT ≃ (V/T)[pⁿ]` commutes with the actions, by naturality of the connecting
map. -/
private theorem coe_quotientPowSMulTopLinearEquiv_ρ_apply (n : ℕ) (g : G)
    (x : (quotientPowSMulTop X T hT n).V) :
    (quotientPowSMulTopLinearEquiv X T hT hTo hρ n ((quotientPowSMulTop X T hT n).ρ g x) :
      X.V ⧸ T) = (quotient X T hT).ρ g (quotientPowSMulTopLinearEquiv X T hT hTo hρ n x) := by
  have hαβ : (X.ρ g).toLinearMap ∘ₗ T.subtype =
      T.subtype ∘ₗ ((subrepresentation X T hT).ρ g).toLinearMap :=
    LinearMap.ext fun t ↦ (congrArg Subtype.val (subrepresentation_ρ_apply X T hT g t)).symm
  have hβγ : ((quotient X T hT).ρ g).toLinearMap ∘ₗ T.mkQ = T.mkQ ∘ₗ (X.ρ g).toLinearMap :=
    LinearMap.ext fun v ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
      exact ContRepresentation.quotient_apply_mk ..
  have h := torsionByδ_comp_torsionByMap (r := (p : ℤ_[p]) ^ n)
    (LinearMap.exact_subtype_mkQ T) T.injective_subtype T.mkQ_surjective
    (LinearMap.exact_subtype_mkQ T) T.injective_subtype T.mkQ_surjective hαβ hβγ
  rw [quotientPowSMulTopLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply]
  refine (congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 ?_ :
    _ = torsionByMap _ ((quotient X T hT).ρ g).toLinearMap _)).trans (coe_torsionByMap_apply _ _ _)
  rw [torsionByδEquiv_apply, ← LinearMap.comp_apply, h, LinearMap.comp_apply,
    ← torsionByδEquiv_apply (hr := bijective_pow_smul X n), LinearEquiv.apply_symm_apply]
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ContRepresentation.quotient_apply_mk ..

/-- **`T/pⁿT ≅ (V/T)[pⁿ]`.** For an open `G`-stable `ℤ_[p]`-submodule `T` of a topological
`ℚ_[p]`-module `V`, the map `t ↦ p⁻ⁿ t mod T` is an isomorphism of topological representations from
`T/pⁿT` onto the `pⁿ`-torsion `(V/T)[pⁿ] = p⁻ⁿT/T` of `V/T`, both of which are discrete. -/
noncomputable def quotientPowSMulTopIso [ContinuousConstSMul ℚ_[p] X.V] (n : ℕ) :
    quotientPowSMulTop X T hT n ≅ ((subrepresentationDiagram
      (quotientSmoothDiscrete X T hT hTo hρ)
      (powTorsionBy (quotientSmoothDiscrete X T hT hTo hρ)
        (p : ℤ_[p]))).obj n).obj :=
  have : DiscreteTopology (quotientPowSMulTop X T hT n).V :=
    discreteTopology_quotient _ _ _ (isOpen_padicInt_pow_smul_top hTo n)
  have : DiscreteTopology (quotient X T hT).V := discreteTopology_quotient X T hT hTo
  let e : ContRepresentation.Equiv (quotientPowSMulTop X T hT n).ρ _ :=
    .mk { quotientPowSMulTopLinearEquiv X T hT hTo hρ n with
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology } fun g ↦
      ContinuousLinearMap.ext fun x ↦ Subtype.ext <|
        (coe_quotientPowSMulTopLinearEquiv_ρ_apply X T hT hTo hρ n g x).trans
          (congrArg Subtype.val (subrepresentation_ρ_apply _ _ _ g _)).symm
  { hom := ofHom e.toContIntertwiningMap
    inv := ofHom e.symm.toContIntertwiningMap
    hom_inv_id := by ext x; exact e.symm_apply_apply x
    inv_hom_id := by ext x; exact e.apply_symm_apply x }

/-- The isomorphism `T/pⁿT ≅ (V/T)[pⁿ]` sends the class of `t` to the class of `p⁻ⁿ t`. -/
@[simp]
theorem coe_quotientPowSMulTopIso_hom_apply_mk [ContinuousConstSMul ℚ_[p] X.V] (n : ℕ) (t : T) :
    ((quotientPowSMulTopIso X T hT hTo hρ n).hom.hom (Submodule.Quotient.mk t)).val =
      Submodule.Quotient.mk (((p : ℚ_[p]) ^ n)⁻¹ • (t : X.V)) :=
  -- the underlying map of `quotientPowSMulTopIso` is `quotientPowSMulTopLinearEquiv` by definition
  coe_quotientPowSMulTopLinearEquiv_mk X T hT hTo hρ n t

/-- The inverse of the isomorphism `T/pⁿT ≅ (V/T)[pⁿ]` sends the class of `v`, killed by `pⁿ` in
`V/T`, to the class of `pⁿ v ∈ T`. -/
@[simp]
theorem quotientPowSMulTopIso_inv_hom_apply_mk [ContinuousConstSMul ℚ_[p] X.V] (n : ℕ) (v : X.V)
    (hv : (Submodule.Quotient.mk v : X.V ⧸ T) ∈
      powTorsionBy (quotientSmoothDiscrete X T hT hTo hρ) (p : ℤ_[p]) n) :
    (quotientPowSMulTopIso X T hT hTo hρ n).inv.hom ⟨Submodule.Quotient.mk v, hv⟩ =
      Submodule.Quotient.mk (⟨(p : ℤ_[p]) ^ n • v, by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
        exact mem_powTorsionBy.1 hv⟩ : T) := by
  rw [← Iso.hom_inv_id_apply (quotientPowSMulTopIso X T hT hTo hρ n) (Submodule.Quotient.mk _)]
  congr 1
  apply Subtype.ext
  rw [coe_quotientPowSMulTopIso_hom_apply_mk]
  dsimp only
  rw [padicInt_pow_smul_eq_padic_pow_smul, inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne _))]

/-- **The transition maps are multiplication by `p`.** Under the isomorphisms
`T/pⁿT ≅ (V/T)[pⁿ]`, the inclusion `(V/T)[pⁿ] ⊆ (V/T)[pⁿ⁺¹]` is the map `T/pⁿT → T/pⁿ⁺¹T` induced
by multiplication by `p`. -/
theorem subrepresentationDiagram_map_quotientPowSMulTopIso_hom_apply_mk
    [ContinuousConstSMul ℚ_[p] X.V] (n : ℕ) (t : T) :
    ((subrepresentationDiagram (quotientSmoothDiscrete X T hT hTo hρ)
        (powTorsionBy (quotientSmoothDiscrete X T hT hTo hρ) (p : ℤ_[p]))).map
          (homOfLE n.le_succ)).hom.hom
        ((quotientPowSMulTopIso X T hT hTo hρ n).hom.hom (Submodule.Quotient.mk t)) =
      (quotientPowSMulTopIso X T hT hTo hρ (n + 1)).hom.hom
        (Submodule.Quotient.mk ((p : ℤ_[p]) • t)) := by
  apply Subtype.ext
  rw [coe_subrepresentationDiagram_map_hom_apply, coe_quotientPowSMulTopIso_hom_apply_mk,
    coe_quotientPowSMulTopIso_hom_apply_mk, Submodule.coe_smul,
    ← pow_one (p : ℤ_[p]), padicInt_pow_smul_eq_padic_pow_smul, smul_smul]
  congr 2
  field_simp [NeZero.ne (p : ℚ_[p])]
  ring

end TopRep
