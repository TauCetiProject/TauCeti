/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.NumberTheory.HeckeRing.Algebra
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.HeckeSum
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Map
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.NumberTheory.HeckeRing.LinearExtension
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The Hecke algebra of a level is the double-coset Hecke ring

Let `U` be a subgroup of a group `G` commensurated by every element of `G`
(`IsHeckeTriple (⊤ : Submonoid G) U U`), for instance a compact open subgroup of a locally
profinite group (`IsHeckeTriple.top_of_isCompact_of_isOpen`), and let `A` be a commutative ring.
There are two Hecke algebras of the pair `(G, U)` over `A`:

* the Hecke algebra of level `U`, `H(G, U; A) = Fun_G(G/U × G/U, A)`
  (`TauCeti.HeckeAlgebraLevel`), whose elements are `G`-invariant kernels on `G/U × G/U` supported
  on finitely many orbits, multiplied as matrices, and which is the endomorphism algebra of the
  permutation module `A[G/U]`;
* the double-coset Hecke ring `𝕋 (⊤ : Submonoid G) U A` of Shimura, free on the double cosets
  `UgU` with the product `[D₁] * [D₂] = ∑_D m(D₁, D₂; D) [D]` given by Shimura's multiplicities.

This file identifies them: `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv` is an isomorphism of
`A`-algebras `H(G, U; A) ≃ₐ[A] 𝕋 (⊤ : Submonoid G) U A`, reading off the coefficient of `UgU` as
the value of a kernel at `(U, gU)`. It sends the indicator of the diagonal orbit of `(U, gU)`,
the basis element `[UgU]` of `H(G, U; A)`, to the basis element of the double coset of `g`
(`TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_indicator_orbit`).

The orbits of `G` on `G/U × G/U` are the double cosets: `(xU, yU)` lies in the orbit of `(U, gU)`
exactly when `x⁻¹ y ∈ U g U`. The structure constants of `H(G, U; A)` are then Shimura's
multiplicities (`TauCeti.HeckeAlgebraLevel.indicator_orbit_mul_indicator_orbit_apply`): the entry
at `(U, ξU)` of `[U g₁ U] * [U g₂ U]` counts the left cosets `yU ⊆ U g₁ U` with
`y⁻¹ ξ ∈ U g₂ U`, and these are the cosets `σᵢ g₁ U` of Shimura's decomposition
`U g₁ U = ⊔ᵢ σᵢ g₁ U` counted by `DoubleCoset.multiplicity_eq_card_filter`.

The comparison is compatible with the action on invariants: through it, the basis element of a
double coset `D` acts on the `U`-invariants of a representation by the Hecke sum of `D`
(`TauCeti.HeckeAlgebraLevel.coe_rightAction_toHeckeRingAlgEquiv_symm_single`), and it commutes
with every change of coefficients (`TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_map`).

## Main definitions

* `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv`: the isomorphism
  `H(G, U; A) ≃ₐ[A] 𝕋 (⊤ : Submonoid G) U A`.

## Main results

* `IsHeckeTriple.top_of_isCompact_of_isOpen`: a compact open subgroup of a topological group is
  commensurated by the whole group.
* `TauCeti.FiniteStabilizerOrbits.of_isHeckeTriple`: for `U` commensurated by `G`, the point
  stabilizers of `G/U` have finite orbits, so `H(G, U; A)` is an algebra.
* `TauCeti.HeckeAlgebraLevel.indicator_orbit_mul_indicator_orbit_apply`: the structure constants
  of `H(G, U; A)` are Shimura's multiplicities.
* `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_apply`,
  `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_apply_mk`: the coefficient of `UgU` is the value
  at `(U, gU)`, for every representative `g`.
* `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_indicator_orbit`,
  `TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv_symm_single_mk`: `[UgU]` corresponds to the
  double coset of `g`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Chapter 3, §3.1
  and Proposition 3.2 (the double-coset Hecke ring and its multiplicities).
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10)
  (the Hecke algebra of a permutation module).
-/

public section
noncomputable section

open MulAction DoubleCoset
open scoped HeckeCosetModule

/-- **A compact open subgroup and the whole group form a Hecke pair**: every element of the group
commensurates a compact open subgroup. -/
theorem IsHeckeTriple.top_of_isCompact_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} (hc : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) : IsHeckeTriple (⊤ : Submonoid G) U U :=
  .of_diagonal le_top (by
    rw [Subgroup.Commensurable.commensurator_eq_top_of_isCompact_of_isOpen hc ho]
    rfl)

namespace TauCeti

variable {G : Type*} [Group G] {U : Subgroup G}

/-- For a subgroup `U` commensurated by `G`, every orbit of a point stabilizer on `G ⧸ U` is
finite. The stabilizer of `aU` is `aUa⁻¹`, and its orbit through `bU` is the translate by `a` of
the set of left cosets of `U` in `U a⁻¹b U`, which is finite by commensurability. -/
instance FiniteStabilizerOrbits.of_isHeckeTriple [IsHeckeTriple (⊤ : Submonoid G) U U] :
    FiniteStabilizerOrbits G (G ⧸ U) where
  finite_orbit x y := by
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    have := Subgroup.fintypeOfIndexNeZero (IsHeckeTriple.commensurable_conjAct_right
      (Δ := (⊤ : Submonoid G)) (H₁ := U) (H₂ := U)
      ⟨a⁻¹ * b, Submonoid.mem_top _⟩).1.relIndex_ne_zero
    have hfin := (Subgroup.isCosetSystem_out_mul U U (a⁻¹ * b)).finite_iff.mp
      (@Finite.of_fintype _ this)
    refine (hfin.image (a • ·)).subset ?_
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    have hsa : a⁻¹ * s * a ∈ U := by
      simpa [mul_assoc] using U.inv_mem (QuotientGroup.eq.mp (mem_stabilizer_iff.mp hs))
    refine ⟨((a⁻¹ * s * a * (a⁻¹ * b) : G) : G ⧸ U),
      ⟨_, mem_doubleCoset.mpr ⟨_, hsa, 1, U.one_mem, by simp⟩, rfl⟩, ?_⟩
    simp [mul_assoc]

namespace HeckeAlgebraLevel

variable {A : Type*} [CommRing A]

/-- An element of `H(G, U; A)` takes the same value at `(xU, yU)` as at `(U, gU)` whenever
`x⁻¹ y ∈ U g U`: the two pairs lie in one diagonal orbit. -/
theorem apply_mk_mk_of_inv_mul_mem_doubleCoset (h : HeckeAlgebraLevel G U A) {g x y : G}
    (hxy : x⁻¹ * y ∈ doubleCoset g (U : Set G) U) :
    (h : (G ⧸ U) × (G ⧸ U) → A) ((x : G ⧸ U), (y : G ⧸ U)) =
      (h : (G ⧸ U) × (G ⧸ U) → A) (((1 : G) : G ⧸ U), (g : G ⧸ U)) := by
  obtain ⟨k, hk⟩ := (mk_mem_orbit_iff_inv_mul_mem_doubleCoset g x y).mpr hxy
  rw [← hk]
  exact (PermutationHecke.mem_iff.1 h.property).1 k _

/-- The representative of a double coset `D` lies in `UgU` exactly when `D` is the double coset
of `g`. -/
private theorem rep_mem_doubleCoset_iff (D : HeckeCoset (⊤ : Submonoid G) U U) (g : G) :
    (D.rep : G) ∈ doubleCoset g (U : Set G) U ↔
      HeckeCoset.mk U U ⟨g, Submonoid.mem_top g⟩ = D := by
  rw [← HeckeCoset.toSet_mk (H₁ := U) (H₂ := U) (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G)),
    HeckeCoset.mem_toSet_iff, HeckeCoset.mk_rep, eq_comm]

/-- The values of `h` on the slice `{(U, gU)}` along the representatives of the double cosets
have finite support: distinct double cosets give distinct diagonal orbits. -/
private theorem finite_support_coeff (h : HeckeAlgebraLevel G U A) :
    (Function.support fun D : HeckeCoset (⊤ : Submonoid G) U U ↦
      (h : (G ⧸ U) × (G ⧸ U) → A) (((1 : G) : G ⧸ U), ((D.rep : G) : G ⧸ U))).Finite := by
  let f (D : HeckeCoset (⊤ : Submonoid G) U U) : orbitRel.Quotient G ((G ⧸ U) × (G ⧸ U)) :=
    Quotient.mk _ (((1 : G) : G ⧸ U), ((D.rep : G) : G ⧸ U))
  have hf : Function.Injective f := fun D D' hDD' ↦ by
    have := orbitRel_apply.mp (Quotient.exact hDD')
    rw [mk_mem_orbit_iff_inv_mul_mem_doubleCoset, inv_one, one_mul, rep_mem_doubleCoset_iff,
      HeckeCoset.mk_rep] at this
    exact this.symm
  exact ((PermutationHecke.mem_iff.1 h.property).2.preimage hf.injOn).subset fun D hD ↦ ⟨_, hD, rfl⟩

variable (G U A) in
/-- The coefficients of `h ∈ H(G, U; A)` along the double cosets: the coefficient of `D` is the
value of `h` at `(U, rep D · U)`. -/
private def coeff : HeckeAlgebraLevel G U A →ₗ[A] 𝕋 (⊤ : Submonoid G) U A where
  toFun h := HeckeCosetModule.of (Finsupp.ofSupportFinite _ (finite_support_coeff h))
  map_add' _ _ := HeckeCosetModule.ext fun _ ↦ rfl
  map_smul' _ _ := HeckeCosetModule.ext fun _ ↦ rfl

private theorem coeff_apply (h : HeckeAlgebraLevel G U A)
    (D : HeckeCoset (⊤ : Submonoid G) U U) :
    coeff G U A h D =
      (h : (G ⧸ U) × (G ⧸ U) → A) (((1 : G) : G ⧸ U), ((D.rep : G) : G ⧸ U)) :=
  rfl

/-- An element of `H(G, U; A)` is determined by its coefficients, since every pair of cosets lies
in the diagonal orbit of `(U, rep D · U)` for some double coset `D`. -/
private theorem coeff_injective : Function.Injective (coeff G U A) := by
  intro h₁ h₂ he
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨x, y⟩ := p
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  have hxy := HeckeCoset.mem_doubleCoset_rep_mk (H₁ := U) (H₂ := U)
    (⟨x⁻¹ * y, Submonoid.mem_top _⟩ : (⊤ : Submonoid G))
  rw [apply_mk_mk_of_inv_mul_mem_doubleCoset h₁ hxy, apply_mk_mk_of_inv_mul_mem_doubleCoset h₂ hxy,
    ← coeff_apply, ← coeff_apply, he]

private theorem coeff_indicator_orbit (g : G) :
    coeff G U A ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩ =
      HeckeCosetModule.single A (HeckeCoset.mk U U ⟨g, Submonoid.mem_top g⟩) 1 := by
  classical
  ext D
  rw [coeff_apply, Submodule.coe_mk, HeckeCosetModule.single_apply, Set.indicator_apply,
    mk_mem_orbit_iff_inv_mul_mem_doubleCoset, inv_one, one_mul, rep_mem_doubleCoset_iff,
    Pi.one_apply]

variable (G U A) in
/-- The inverse of `coeff`: the double coset `D` goes to the basis element `[D]`, the indicator of
the diagonal orbit of `(U, rep D · U)`. -/
private def ofCoeff : 𝕋 (⊤ : Submonoid G) U A →ₗ[A] HeckeAlgebraLevel G U A :=
  Finsupp.linearCombination A fun D : HeckeCoset (⊤ : Submonoid G) U U ↦
    ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), ((D.rep : G) : G ⧸ U))⟩

private theorem ofCoeff_single (D : HeckeCoset (⊤ : Submonoid G) U U) (c : A) :
    ofCoeff G U A (HeckeCosetModule.single A D c) =
      c • ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), ((D.rep : G) : G ⧸ U))⟩ :=
  (Finsupp.linearCombination_apply A _).trans (HeckeCosetModule.sum_single_index A (zero_smul _ _))

private theorem coeff_ofCoeff (f : 𝕋 (⊤ : Submonoid G) U A) :
    coeff G U A (ofCoeff G U A f) = f := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | hsingle D c =>
    rw [ofCoeff_single, map_smul, coeff_indicator_orbit, HeckeCoset.mk_rep,
      HeckeCosetModule.smul_single_one]

private theorem ofCoeff_coeff (h : HeckeAlgebraLevel G U A) :
    ofCoeff G U A (coeff G U A h) = h :=
  coeff_injective (coeff_ofCoeff _)

variable [IsHeckeTriple (⊤ : Submonoid G) U U]

/-- **The structure constants of `H(G, U; A)` are Shimura's multiplicities.** The entry at
`(U, ξU)` of the product of the basis elements `[U g₁ U]` and `[U g₂ U]` (the indicators of the
diagonal orbits of `(U, g₁U)` and `(U, g₂U)`) is the multiplicity `m(g₁, g₂; ξ)`: both count the
left cosets `yU ⊆ U g₁ U` with `y⁻¹ ξ ∈ U g₂ U`. -/
theorem indicator_orbit_mul_indicator_orbit_apply (g₁ g₂ ξ : G) :
    ((⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), (g₁ : G ⧸ U))⟩ *
      ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), (g₂ : G ⧸ U))⟩ :
        HeckeAlgebraLevel G U A) : (G ⧸ U) × (G ⧸ U) → A) (((1 : G) : G ⧸ U), (ξ : G ⧸ U)) =
      (multiplicity U U U g₁ g₂ ξ : A) := by
  classical
  set S : Set (G ⧸ U) := {y |
    (((1 : G) : G ⧸ U), y) ∈ orbit G (((1 : G) : G ⧸ U), (g₁ : G ⧸ U)) ∧
      (y, (ξ : G ⧸ U)) ∈ orbit G (((1 : G) : G ⧸ U), (g₂ : G ⧸ U))}
  -- The left cosets `σᵢ g₁ U` of Shimura's decomposition of `U g₁ U` enumerate `S`.
  have hsys := Subgroup.isCosetSystem_out_mul U U g₁
  let e : {i : DecompQuotient U U g₁ | ((i.out : G) * g₁)⁻¹ * ξ ∈ doubleCoset g₂ (U : Set G) U} ≃
      S := by
    refine Equiv.ofBijective (fun i ↦ ⟨(((i.val.out : G) * g₁ : G) : G ⧸ U), ?_, ?_⟩) ⟨?_, ?_⟩
    · rw [mk_mem_orbit_iff_inv_mul_mem_doubleCoset, inv_one, one_mul]
      exact hsys.mem_doubleCoset i.val
    · rw [mk_mem_orbit_iff_inv_mul_mem_doubleCoset]
      exact i.property
    · exact fun i j hij ↦ Subtype.ext (hsys.injective (congrArg Subtype.val hij))
    · rintro ⟨y, hy₁, hy₂⟩
      induction y using QuotientGroup.induction_on with | H k => ?_
      rw [mk_mem_orbit_iff_inv_mul_mem_doubleCoset, inv_one, one_mul] at hy₁
      obtain ⟨i, hi⟩ : (k : G ⧸ U) ∈ Set.range fun i : DecompQuotient U U g₁ ↦
          (((i.out : G) * g₁ : G) : G ⧸ U) := by
        rw [(Subgroup.isCosetSystem_iff_injective_and_range_eq.mp hsys).2]
        exact ⟨k, hy₁, rfl⟩
      refine ⟨⟨i, ?_⟩, Subtype.ext hi⟩
      rw [← hi, mk_mem_orbit_iff_inv_mul_mem_doubleCoset] at hy₂
      exact hy₂
  have := Subgroup.fintypeOfIndexNeZero (IsHeckeTriple.commensurable_conjAct_right
    (Δ := (⊤ : Submonoid G)) (H₁ := U) (H₂ := U) ⟨g₁, Submonoid.mem_top _⟩).1.relIndex_ne_zero
  have hfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  -- Each term of the matrix product is the indicator of `S`.
  have hterm (y : G ⧸ U) :
      Set.indicator (orbit G (((1 : G) : G ⧸ U), (g₁ : G ⧸ U))) 1 (((1 : G) : G ⧸ U), y) *
        Set.indicator (orbit G (((1 : G) : G ⧸ U), (g₂ : G ⧸ U))) 1 (y, (ξ : G ⧸ U)) =
      S.indicator (1 : G ⧸ U → A) y := by
    by_cases h₁ : (((1 : G) : G ⧸ U), y) ∈ orbit G (((1 : G) : G ⧸ U), (g₁ : G ⧸ U)) <;>
    by_cases h₂ : (y, (ξ : G ⧸ U)) ∈ orbit G (((1 : G) : G ⧸ U), (g₂ : G ⧸ U)) <;>
    simp [S, h₁, h₂]
  rw [PermutationHecke.mul_apply, multiplicity_eq_card_filter, Nat.card_congr e,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hfin]
  simp only [hterm]
  rw [← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp

private theorem ofCoeff_mul (f₁ f₂ : 𝕋 (⊤ : Submonoid G) U A) :
    ofCoeff G U A (f₁ * f₂) = ofCoeff G U A f₁ * ofCoeff G U A f₂ := by
  refine LinearMap.map_mul_of_basis _ (fun D₁ D₂ ↦ coeff_injective ?_) f₁ f₂
  classical
  ext D
  rw [coeff_ofCoeff, ofCoeff_single, ofCoeff_single, one_smul, one_smul, coeff_apply,
    indicator_orbit_mul_indicator_orbit_apply, HeckeCosetModule.single_mul_single, one_smul,
    one_smul, HeckeCosetModule.structureConstants_apply]

variable (G U A) in
private def linearEquiv : HeckeAlgebraLevel G U A ≃ₗ[A] 𝕋 (⊤ : Submonoid G) U A :=
  { coeff G U A with
    invFun := ofCoeff G U A
    left_inv := ofCoeff_coeff
    right_inv := coeff_ofCoeff }

omit [IsHeckeTriple (⊤ : Submonoid G) U U] in
private theorem linearEquiv_apply (h : HeckeAlgebraLevel G U A) :
    linearEquiv G U A h = coeff G U A h :=
  rfl

private theorem linearEquiv_mul (h₁ h₂ : HeckeAlgebraLevel G U A) :
    linearEquiv G U A (h₁ * h₂) = linearEquiv G U A h₁ * linearEquiv G U A h₂ := by
  rw [linearEquiv_apply, linearEquiv_apply, linearEquiv_apply, ← coeff_ofCoeff (_ * _),
    ofCoeff_mul, ofCoeff_coeff, ofCoeff_coeff]

variable (G U A) in
/-- **The Hecke algebra of level `U` is the double-coset Hecke ring.** For `U` commensurated by
`G`, reading off the value of a kernel at `(U, gU)` as the coefficient of the double coset `UgU`
is an isomorphism of `A`-algebras `H(G, U; A) ≃ₐ[A] 𝕋 (⊤ : Submonoid G) U A`, from the matrix
product of kernels to Shimura's product of double cosets. -/
def toHeckeRingAlgEquiv : HeckeAlgebraLevel G U A ≃ₐ[A] 𝕋 (⊤ : Submonoid G) U A :=
  AlgEquiv.ofLinearEquiv (linearEquiv G U A)
    (by
      -- A multiplicative bijection preserves the identity.
      have h := linearEquiv_mul (1 : HeckeAlgebraLevel G U A) ((linearEquiv G U A).symm 1)
      rwa [one_mul, LinearEquiv.apply_symm_apply, mul_one, eq_comm] at h)
    linearEquiv_mul

/-- The coefficient of a double coset `D` is the value at `(U, gU)` for the chosen representative
`g` of `D`. -/
@[simp]
theorem toHeckeRingAlgEquiv_apply (h : HeckeAlgebraLevel G U A)
    (D : HeckeCoset (⊤ : Submonoid G) U U) :
    toHeckeRingAlgEquiv G U A h D =
      (h : (G ⧸ U) × (G ⧸ U) → A) (((1 : G) : G ⧸ U), ((D.rep : G) : G ⧸ U)) :=
  (rfl)

/-- The coefficient of the double coset `UgU` is the value at `(U, gU)`, for every
representative `g`. -/
theorem toHeckeRingAlgEquiv_apply_mk (h : HeckeAlgebraLevel G U A) (g : G) :
    toHeckeRingAlgEquiv G U A h (HeckeCoset.mk U U ⟨g, Submonoid.mem_top g⟩) =
      (h : (G ⧸ U) × (G ⧸ U) → A) (((1 : G) : G ⧸ U), (g : G ⧸ U)) := by
  rw [toHeckeRingAlgEquiv_apply]
  refine (apply_mk_mk_of_inv_mul_mem_doubleCoset h (x := 1) ?_).symm
  rw [inv_one, one_mul]
  exact HeckeCoset.mem_doubleCoset_rep_mk _

/-- The basis element `[UgU]` of `H(G, U; A)`, the indicator of the diagonal orbit of `(U, gU)`,
corresponds to the double coset of `g`. -/
@[simp]
theorem toHeckeRingAlgEquiv_indicator_orbit (g : G) :
    toHeckeRingAlgEquiv G U A
        ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩ =
      HeckeCosetModule.single A (HeckeCoset.mk U U ⟨g, Submonoid.mem_top g⟩) 1 :=
  coeff_indicator_orbit g

/-- The inverse comparison sends `c` times a double coset `D` to `c` times the indicator of the
diagonal orbit of `(U, gU)`, for the chosen representative `g` of `D`. -/
theorem toHeckeRingAlgEquiv_symm_single (D : HeckeCoset (⊤ : Submonoid G) U U) (c : A) :
    (toHeckeRingAlgEquiv G U A).symm (HeckeCosetModule.single A D c) =
      c • ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), ((D.rep : G) : G ⧸ U))⟩ :=
  ofCoeff_single D c

/-- The inverse comparison sends `c` times the double coset of `g` to `c` times the indicator of
the diagonal orbit of `(U, gU)`, for every representative `g`. -/
theorem toHeckeRingAlgEquiv_symm_single_mk (g : G) (c : A) :
    (toHeckeRingAlgEquiv G U A).symm
        (HeckeCosetModule.single A (HeckeCoset.mk U U ⟨g, Submonoid.mem_top g⟩) c) =
      c • ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩ := by
  rw [AlgEquiv.symm_apply_eq, map_smul, toHeckeRingAlgEquiv_indicator_orbit,
    HeckeCosetModule.smul_single_one]

/-- The comparison commutes with change of coefficients along `f : A →+* B`: the coefficients
of `PermutationHecke.map f h` are the images under `f` of those of `h`. -/
theorem toHeckeRingAlgEquiv_map {B : Type*} [CommRing B] (f : A →+* B)
    (h : HeckeAlgebraLevel G U A) (D : HeckeCoset (⊤ : Submonoid G) U U) :
    toHeckeRingAlgEquiv G U B (PermutationHecke.map f h) D = f (toHeckeRingAlgEquiv G U A h D) := by
  rw [toHeckeRingAlgEquiv_apply, toHeckeRingAlgEquiv_apply, PermutationHecke.coe_map,
    Function.comp_apply]

section RightAction

variable {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)

/-- **The comparison is compatible with the action on invariants.** The element of
`H(G, U; A)` corresponding to a double coset `D` acts on a `U`-invariant vector `v` by the Hecke
sum of `D` applied to `q_v : δ_x ↦ ρ(x)⁻¹ v` and evaluated on `δ_1`. -/
theorem coe_rightAction_toHeckeRingAlgEquiv_symm_single (D : HeckeCoset (⊤ : Submonoid G) U U)
    (v : Representation.invariants (ρ.comp U.subtype)) :
    (rightAction ρ (MulOpposite.op
        ((toHeckeRingAlgEquiv G U A).symm (HeckeCosetModule.single A D 1))) v : V) =
      HeckeCoset.heckeSum D ((Representation.leftRegular A G).comp (⊤ : Submonoid G).subtype)
        (Submonoid.mem_top _) le_top (heckeTestMap ρ v) (MonoidAlgebra.single 1 1) := by
  rw [toHeckeRingAlgEquiv_symm_single, one_smul, heckeSum_heckeTestMap_single_one,
    HeckeCoset.rep_def]

end RightAction

end HeckeAlgebraLevel

end TauCeti
