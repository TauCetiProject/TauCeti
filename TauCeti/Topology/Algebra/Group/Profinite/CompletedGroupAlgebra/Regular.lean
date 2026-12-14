/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.IsIntegral.Regular
public import TauCeti.RingTheory.Iwasawa.CompletedCoordinate
public import TauCeti.Topology.Algebra.Group.Profinite.CentralPadicInt
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis
import TauCeti.Algebra.Module.Torsion.Localization

/-!
# Regular elements of completed group algebras over a central open subgroup

Let `P` be an open subgroup of finite index of a topological group `Γ`, contained in the centre
of `Γ`. Then the completed group algebra `R[[P]]` is commutative, its image in `R[[Γ]]` is central
(`TauCeti.completedGroupAlgebra.range_map_le_center`), so `R[[Γ]]` is an `R[[P]]`-algebra
(`TauCeti.completedGroupAlgebra.algebraOfLeCenter`), and `R[[Γ]]` is a free `R[[P]]`-module of
rank `[Γ : P]` (`TauCeti.completedGroupAlgebra.free_of_isOpen`). So `R[[Γ]]` is an algebra, finite
and free, over the commutative ring `R[[P]]`, and when `R[[P]]` is a domain the results of
`TauCeti.RingTheory.IntegralClosure.IsIntegral.Regular` apply to every element of `R[[Γ]]`:

* an element `x` of `R[[Γ]]` is left regular exactly when some nonzero `c ∈ R[[P]]` is a left
  multiple `a * x` of `x`, and right regular exactly when some nonzero `c` is a right multiple
  `x * a`;
* left and right regularity agree in `R[[Γ]]`.

Equivalently, after base change to the fraction field `K` of `R[[P]]`, `R[[Γ]]` embeds in the
finite-dimensional `K`-algebra `K ⊗[R[[P]]] R[[Γ]]`, and the regular elements of `R[[Γ]]` are
exactly those that become units there.

The case of interest is a finite-by-`ℤ_p` profinite group: the quotient `G ⧸ J` of a profinite
group `G` with `G ⧸ H ≅ ℤ_p` by a normal subgroup `J ≤ H` of `G` open in `H`. It has an open
central subgroup `Π ≅ ℤ_p` (`TauCeti.exists_openSubgroup_quotient_le_center`), whose completed
group algebra `O[[Π]] ≅ O⟦T⟧` is a domain for every complete noetherian local domain `O` in which
`p` is not a unit, for instance `O = ℤ_p` or `O = 𝔽_p`
(`TauCeti.completedGroupAlgebra.isDomain_of_continuousMulEquiv`). So left and right regularity
agree in `O[[G ⧸ J]]` (`TauCeti.completedGroupAlgebra.isLeftRegular_iff_isRightRegular_quotient`).
For `O = 𝔽_p` this is the left-right symmetry of Coates, Fukaya, Kato, Sujatha and Venjakob's
criteria for membership in the canonical Ore set, which they derive from the finite-dimensional
algebra `V(G/J) = R(Π) ⊗_{Ω(Π)} Ω(G/J)`.

## Main definitions

* `TauCeti.completedGroupAlgebra.algebraOfLeCenter`: the `R[[P]]`-algebra structure of `R[[Γ]]`
  for a commutative subgroup `P` contained in the centre.

## Main results

* `TauCeti.completedGroupAlgebra.isIntegral_algebraOfLeCenter`,
  `TauCeti.completedGroupAlgebra.isTorsionFree_algebraOfLeCenter`: for `P` open and central of
  finite index, `R[[Γ]]` is integral and torsion-free over `R[[P]]`.
* `TauCeti.completedGroupAlgebra.isLeftRegular_iff_exists_mul_eq_map`,
  `TauCeti.completedGroupAlgebra.isRightRegular_iff_exists_mul_eq_map`: regularity in `R[[Γ]]` is
  divisibility of a nonzero element of `R[[P]]`, for `P` open and central with `R[[P]]` a domain.
* `TauCeti.completedGroupAlgebra.isLeftRegular_iff_isRightRegular_of_le_center`: left and right
  regularity agree in `R[[Γ]]`.
* `TauCeti.completedGroupAlgebra.includeRight_injective_of_le_center`: `R[[Γ]]` embeds in its base
  change to a localization of `R[[P]]` at non-zero-divisors.
* `TauCeti.completedGroupAlgebra.isUnit_includeRight_iff_isLeftRegular`,
  `TauCeti.completedGroupAlgebra.isUnit_includeRight_iff_isRightRegular`: an element of `R[[Γ]]`
  becomes a unit of `K ⊗[R[[P]]] R[[Γ]]` exactly when it is regular.
* `TauCeti.completedGroupAlgebra.isLeftRegular_iff_isRightRegular_quotient`: left and right
  regularity agree in `O[[G ⧸ J]]` for a finite-by-`ℤ_p` quotient `G ⧸ J`.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The `GL₂` main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2, equations (5)–(6) and
  Lemmas 2.1–2.2.
-/

public section

open IsLocalRing
open scoped TensorProduct

namespace TauCeti.completedGroupAlgebra

section Central

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {P : Subgroup Γ}

variable (R) in
/-- **The `R[[P]]`-algebra structure of `R[[Γ]]`** for a commutative subgroup `P` contained in the
centre of `Γ`: scalars act through the map `R[[P]] → R[[Γ]]` induced by the inclusion, whose image
is central. It is not an instance, since it depends on the hypothesis `hc`. -/
noncomputable abbrev algebraOfLeCenter [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) :
    Algebra (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) :=
  (map R P.subtype P.continuous_subtype).toRingHom.toAlgebra' fun c x ↦
    (Subalgebra.mem_center_iff.mp (range_map_le_center R P.subtype P.continuous_subtype
      (by rw [Subgroup.range_subtype]; exact hc) ⟨c, rfl⟩) x).symm

/-- Under `algebraOfLeCenter`, an element of `R[[P]]` acts through the map induced by the
inclusion `P → Γ`. -/
@[simp]
theorem algebraMap_algebraOfLeCenter [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ)
    (c : completedGroupAlgebra R P) :
    letI := algebraOfLeCenter R hc
    algebraMap (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) c =
      map R P.subtype P.continuous_subtype c :=
  rfl

variable [SeparatelyContinuousMul Γ]

variable (R) in
/-- Over the completed group algebra of an open central subgroup `P` of finite index, `R[[Γ]]` is
integral, being a finite `R[[P]]`-module. -/
theorem isIntegral_algebraOfLeCenter (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) :
    letI := algebraOfLeCenter R hc
    Algebra.IsIntegral (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) := by
  let := algebraOfLeCenter R hc
  have : Module.Finite (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) :=
    finite_of_isOpen R hP
  infer_instance

variable (R) in
/-- Over the completed group algebra of an open central subgroup `P` of finite index, `R[[Γ]]` is
torsion-free, being a free `R[[P]]`-module. -/
theorem isTorsionFree_algebraOfLeCenter (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) :
    letI := algebraOfLeCenter R hc
    Module.IsTorsionFree (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) := by
  let := algebraOfLeCenter R hc
  have : Module.Free (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) := free_of_isOpen R hP
  infer_instance

/-- The setup shared by the regularity criteria: a central subgroup `P` is commutative, and for
`P` open of finite index every `x ∈ R[[Γ]]` is integral over `R[[P]]` and `R[[Γ]]` is
torsion-free over `R[[P]]`. -/
private theorem exists_isIntegral_and_isTorsionFree (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) (x : completedGroupAlgebra R Γ) :
    ∃ h : IsMulCommutative P, haveI := h; letI := algebraOfLeCenter R hc
      IsIntegral (completedGroupAlgebra R P) x ∧
        Module.IsTorsionFree (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) := by
  have hP' : IsMulCommutative P :=
    .of_setLike_mul_comm fun a _ b hb ↦ (Subgroup.mem_center_iff.mp (hc hb) a)
  exact ⟨hP', (isIntegral_algebraOfLeCenter R hP hc).isIntegral x,
    isTorsionFree_algebraOfLeCenter R hP hc⟩

/-- **Left regularity in a completed group algebra.** Let `P` be an open central subgroup of
finite index of `Γ` whose completed group algebra `R[[P]]` is a domain. An element `x` of `R[[Γ]]`
is left regular exactly when some nonzero `c ∈ R[[P]]` is a left multiple of `x`:
`a * x = c` for some `a ∈ R[[Γ]]`. -/
theorem isLeftRegular_iff_exists_mul_eq_map (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) :
    IsLeftRegular x ↔ ∃ c : completedGroupAlgebra R P, c ≠ 0 ∧
      ∃ a : completedGroupAlgebra R Γ, a * x = map R P.subtype P.continuous_subtype c := by
  obtain ⟨_, hx, _⟩ := exists_isIntegral_and_isTorsionFree hP hc x
  let := algebraOfLeCenter R hc
  exact hx.isLeftRegular_iff_exists_mul_eq_algebraMap

/-- **Right regularity in a completed group algebra.** Let `P` be an open central subgroup of
finite index of `Γ` whose completed group algebra `R[[P]]` is a domain. An element `x` of `R[[Γ]]`
is right regular exactly when some nonzero `c ∈ R[[P]]` is a right multiple of `x`:
`x * a = c` for some `a ∈ R[[Γ]]`. -/
theorem isRightRegular_iff_exists_mul_eq_map (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) :
    IsRightRegular x ↔ ∃ c : completedGroupAlgebra R P, c ≠ 0 ∧
      ∃ a : completedGroupAlgebra R Γ, x * a = map R P.subtype P.continuous_subtype c := by
  obtain ⟨_, hx, _⟩ := exists_isIntegral_and_isTorsionFree hP hc x
  let := algebraOfLeCenter R hc
  exact hx.isRightRegular_iff_exists_mul_eq_algebraMap

/-- **Left and right regularity agree** in the completed group algebra `R[[Γ]]` of a group with
an open central subgroup `P` of finite index whose completed group algebra `R[[P]]` is a
domain. -/
theorem isLeftRegular_iff_isRightRegular_of_le_center (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    (hc : P ≤ Subgroup.center Γ) [IsDomain (completedGroupAlgebra R P)]
    (x : completedGroupAlgebra R Γ) : IsLeftRegular x ↔ IsRightRegular x := by
  obtain ⟨_, hx, _⟩ := exists_isIntegral_and_isTorsionFree hP hc x
  let := algebraOfLeCenter R hc
  exact hx.isLeftRegular_iff_isRightRegular

open Algebra.TensorProduct

variable (R) in
/-- **`R[[Γ]]` embeds in its base change to a localization of `R[[P]]`.** For an open central
subgroup `P` of finite index and a localization `K` of `R[[P]]` at a submonoid `S` of
non-zero-divisors, such as its fraction field, `a ↦ 1 ⊗ a` is injective from `R[[Γ]]` to
`K ⊗[R[[P]]] R[[Γ]]`. -/
theorem includeRight_injective_of_le_center (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) (K : Type*) [CommRing K]
    [Algebra (completedGroupAlgebra R P) K] {S : Submonoid (completedGroupAlgebra R P)}
    [IsLocalization S K] (hS : S ≤ nonZeroDivisors (completedGroupAlgebra R P)) :
    letI := algebraOfLeCenter R hc
    Function.Injective (includeRight : completedGroupAlgebra R Γ →ₐ[completedGroupAlgebra R P]
      K ⊗[completedGroupAlgebra R P] completedGroupAlgebra R Γ) := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  exact Module.IsTorsionFree.mk_one_injective_of_isLocalization K hS

/-- **Units of the generic fibre and left regularity.** For an open central subgroup `P` of finite
index and a fraction field `K` of `R[[P]]`, an element `x` of `R[[Γ]]` becomes a unit of
`K ⊗[R[[P]]] R[[Γ]]` exactly when it is left regular. -/
theorem isUnit_includeRight_iff_isLeftRegular (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) (K : Type*) [Field K]
    [Algebra (completedGroupAlgebra R P) K] [IsFractionRing (completedGroupAlgebra R P) K]
    (x : completedGroupAlgebra R Γ) :
    letI := algebraOfLeCenter R hc
    IsUnit (includeRight x : K ⊗[completedGroupAlgebra R P] completedGroupAlgebra R Γ) ↔
      IsLeftRegular x := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  exact ((isIntegral_algebraOfLeCenter R hP hc).isIntegral x).isUnit_includeRight_iff_isLeftRegular
    K

/-- **Units of the generic fibre and right regularity.** For an open central subgroup `P` of
finite index and a fraction field `K` of `R[[P]]`, an element `x` of `R[[Γ]]` becomes a unit of
`K ⊗[R[[P]]] R[[Γ]]` exactly when it is right regular. -/
theorem isUnit_includeRight_iff_isRightRegular (hP : IsOpen (P : Set Γ)) [P.FiniteIndex]
    [IsMulCommutative P] (hc : P ≤ Subgroup.center Γ) (K : Type*) [Field K]
    [Algebra (completedGroupAlgebra R P) K] [IsFractionRing (completedGroupAlgebra R P) K]
    (x : completedGroupAlgebra R Γ) :
    letI := algebraOfLeCenter R hc
    IsUnit (includeRight x : K ⊗[completedGroupAlgebra R P] completedGroupAlgebra R Γ) ↔
      IsRightRegular x := by
  let := algebraOfLeCenter R hc
  have := isTorsionFree_algebraOfLeCenter R hP hc
  exact ((isIntegral_algebraOfLeCenter R hP hc).isIntegral x).isUnit_includeRight_iff_isRightRegular
    K

end Central

section PadicInt

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
  [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- **Left and right regularity agree in `O[[G ⧸ J]]`.** Let `G` be a profinite group, `H` a
normal subgroup with `G ⧸ H ≅ ℤ_p`, and `J ≤ H` a normal subgroup of `G` that is open in `H`. Over
a complete noetherian local domain `O` in which `p` is not a unit, such as `ℤ_p` or `𝔽_p`, an
element of the completed group algebra `O[[G ⧸ J]]` is left regular exactly when it is right
regular. -/
theorem isLeftRegular_iff_isRightRegular_quotient (hp : (p : O) ∈ maximalIdeal O) {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {H : Subgroup G} [H.Normal] (e : G ⧸ H ≃ₜ* Multiplicative ℤ_[p])
    {J : Subgroup G} [J.Normal] (hJH : J ≤ H) (hJ : IsOpen (J.subgroupOf H : Set H))
    (x : completedGroupAlgebra O (G ⧸ J)) : IsLeftRegular x ↔ IsRightRegular x := by
  obtain ⟨P, -, e', hc, -⟩ := exists_openSubgroup_quotient_le_center e hJH hJ
  have := isDomain_of_continuousMulEquiv hp e'
  exact isLeftRegular_iff_isRightRegular_of_le_center P.isOpen hc x

end PadicInt

end TauCeti.completedGroupAlgebra
