/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Extending characters from a subgroup

Let `G` be a commutative topological group, `H` a subgroup and `N` an open subgroup of finite
index. A character `χ : H →* Mˣ` extends to a continuous character `Ψ : G →* Mˣ` trivial on `N`
exactly when `χ` is trivial on `H ⊓ N`, provided the coefficient monoid `M` has enough roots of
unity for the exponent of `G ⧸ N`. Such an extension factors through the finite group `G ⧸ N`,
so it has finite image, of exponent dividing that of `G ⧸ N`.

The extension is built in the finite group `G ⧸ N`: the condition on `χ` says it kills the
kernel of the map `H → G ⧸ N`, so `MonoidHom.exists_comp_eq_iff_ker_le_ker` extends it along
that map to a character of `G ⧸ N`, and composing with the quotient map gives a character of `G`
which is continuous because `G ⧸ N` is discrete. Nothing about `N` beyond openness and finite
index is used; in particular `N` is supplied, not constructed. For complex coefficients the
roots-of-unity hypothesis holds by `IsSepClosed.hasEnoughRootsOfUnity`, the exponent of the
finite group `G ⧸ N` being nonzero.

This is the abstract step in the construction of idele class characters with prescribed local
components, where `G` is the idele class group and `N` the image of an open subgroup of the ideles.

Alternatively, if `H` is open and the target is divisible abelian, a continuous character on `H`
extends trivially on `N` exactly when it kills `H ⊓ N`. The algebraic extension is obtained in
`G ⧸ N`, and continuity follows from the restriction to `H`. Neither closedness of `N` nor
finite index is needed. This is the extension step for prescribed local and archimedean data
in constructing Hecke characters.

Finally, let `G` be a commutative nonarchimedean group, so that every neighbourhood of `1`
contains an open subgroup, and let the target be divisible abelian. A character of any subgroup
`H` extends to a character of `G` with open kernel exactly when its own kernel is open in `H`.

An extension along a homomorphism `f : H → G` instead of an inclusion exists when `f` is a closed
map with open image and the target is divisible abelian: a continuous character `χ` of `H` is
`ψ ∘ f` for a continuous character `ψ` of `G` exactly when it kills the kernel of `f`. This applies
to norm maps, which are proper with open image.

## Main results

* `MonoidHom.exists_continuous_domRestrict_eq_of_subgroupOf_le_ker`: a character of `H` trivial on
  `H ⊓ N` extends to a continuous character of `G` trivial on `N`, with finite image of exponent
  dividing that of `G ⧸ N`.
* `MonoidHom.exists_continuous_domRestrict_eq_iff`: such a continuous extension trivial on `N`
  exists if and only if the character is trivial on `H ⊓ N`.
* `MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen`: the extension criterion for a
  character on an open `H` with divisible abelian target.
* `MonoidHom.exists_domRestrict_eq_and_isOpen_ker_iff`: on a commutative nonarchimedean group, a
  character of a subgroup into a divisible abelian group extends to a character with open kernel
  if and only if its kernel is open.
* `ContinuousMonoidHom.exists_comp_eq_iff_ker_le_ker_of_isClosedMap`: the factorization criterion
  for a character along a closed homomorphism with open image, with divisible abelian target.

## References

* L. Clozel, M. Harris, R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l Galois
  representations*, Publ. Math. IHÉS 108 (2008), proof of Lemma 4.1.1.
* A. Raghuram, *Notes on the Arithmetic of Hecke L-Functions*, §4.
* `New.AutChar.exists_hasWeight_of_prod_eq_one` in `Lib/ClassField/HeckeCharacter/Basic` of
  lsernau/grh-lean (`72fead1`), for the norm-one torus application.
-/

public section

namespace MonoidHom

variable {G M : Type*} [CommGroup G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [CommMonoid M] [TopologicalSpace M] {H N : Subgroup G}

/-- **Extension of characters through a finite quotient by an open subgroup.** Let `N` be an open
subgroup of finite index of a commutative topological group `G`, and let `M` have enough roots of
unity for the exponent of `G ⧸ N`. A character `χ` of a subgroup `H` that is trivial on `H ⊓ N`
extends to a continuous character `Ψ` of `G` that is trivial on `N`; its image is finite, of
exponent dividing that of `G ⧸ N`. -/
theorem exists_continuous_domRestrict_eq_of_subgroupOf_le_ker (hN : IsOpen (N : Set G))
    [N.FiniteIndex] [HasEnoughRootsOfUnity M (Monoid.exponent (G ⧸ N))] (χ : H →* Mˣ)
    (hχ : N.subgroupOf H ≤ χ.ker) :
    ∃ Ψ : G →* Mˣ, Continuous Ψ ∧ Ψ.domRestrict H = χ ∧ N ≤ Ψ.ker ∧ Finite Ψ.range ∧
      Monoid.exponent Ψ.range ∣ Monoid.exponent (G ⧸ N) := by
  -- Extend `χ` along the map `H → G ⧸ N`, whose kernel is `N.subgroupOf H`.
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  obtain ⟨φ, hφ⟩ := (exists_comp_eq_iff_ker_le_ker (R := M) f χ).mpr fun h hh ↦
    hχ (by simpa [f, Subgroup.mem_subgroupOf] using hh)
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  have hr : (φ.comp (QuotientGroup.mk' N)).range = φ.range := by
    rw [range_comp, range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective N), ← range_eq_map]
  refine ⟨φ.comp (QuotientGroup.mk' N),
    (continuous_of_discreteTopology (f := φ)).comp QuotientGroup.continuous_mk, ?_,
    fun n hn ↦ by simp [(QuotientGroup.eq_one_iff n).mpr hn],
    hr ▸ Finite.of_surjective _ φ.rangeRestrict_surjective,
    hr ▸ MonoidHom.exponent_dvd φ.rangeRestrict_surjective⟩
  exact ext fun h ↦ by simpa [f] using congr($hφ h)

/-- **The finite-quotient extension criterion.** Let `N` be an open subgroup of finite index of a
commutative topological group `G`, and let `M` have enough roots of unity for the exponent of
`G ⧸ N`. A character `χ` of a subgroup `H` extends to a continuous character of `G` trivial on
`N` if and only if `χ` is trivial on `H ⊓ N`. -/
theorem exists_continuous_domRestrict_eq_iff (hN : IsOpen (N : Set G)) [N.FiniteIndex]
    [HasEnoughRootsOfUnity M (Monoid.exponent (G ⧸ N))] (χ : H →* Mˣ) :
    (∃ Ψ : G →* Mˣ, Continuous Ψ ∧ Ψ.domRestrict H = χ ∧ N ≤ Ψ.ker) ↔
      N.subgroupOf H ≤ χ.ker := by
  refine ⟨?_, fun hχ ↦ ?_⟩
  · rintro ⟨Ψ, -, rfl, hΨ⟩ h hh
    exact hΨ (Subgroup.mem_subgroupOf.mp hh)
  · obtain ⟨Ψ, hc, hΨ, hN', -⟩ := exists_continuous_domRestrict_eq_of_subgroupOf_le_ker hN χ hχ
    exact ⟨Ψ, hc, hΨ, hN'⟩

end MonoidHom

namespace MonoidHom

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [ContinuousConstSMul G G]
  [CommGroup A] [TopologicalSpace A] [ContinuousConstSMul A A] {H N : Subgroup G}

/-- When left translations are continuous and the target group is divisible, a character on an
open subgroup extends continuously and trivially on `N` exactly when it is continuous and kills
`H ∩ N`. -/
theorem exists_continuous_domRestrict_eq_iff_of_isOpen [IsRootableBy A ℕ] (χ : H →* A)
    (hH : IsOpen (H : Set G)) :
    (∃ ψ : G →* A, Continuous ψ ∧ ψ.domRestrict H = χ ∧ N ≤ ψ.ker) ↔
      Continuous χ ∧ N.subgroupOf H ≤ χ.ker := by
  refine ⟨?_, fun ⟨hc, hχ⟩ ↦ ?_⟩
  · rintro ⟨ψ, hc, rfl, hN⟩
    exact ⟨(ψ.continuous_iff_continuous_domRestrict_of_isOpen hH).mp hc,
      fun x hx ↦ hN (Subgroup.mem_subgroupOf.mp hx)⟩
  let f := (QuotientGroup.mk' N).comp H.subtype
  have hf : f.ker = N.subgroupOf H := by
    rw [← comap_ker, QuotientGroup.ker_mk', Subgroup.comap_subtype]
  obtain ⟨φ, hφ⟩ := (f.exists_comp_eq_iff_ker_le_ker_of_isRootableBy χ).mpr (hf ▸ hχ)
  let ψ := φ.comp (QuotientGroup.mk' N)
  have hψ : ψ.domRestrict H = χ := ext fun x ↦ by
    simpa [ψ, f] using DFunLike.congr_fun hφ x
  refine ⟨ψ, (ψ.continuous_iff_continuous_domRestrict_of_isOpen hH).mpr (hψ ▸ hc), hψ, ?_⟩
  intro x hx
  exact mem_ker.mpr (by simp [ψ, (QuotientGroup.eq_one_iff x).mpr hx])

end MonoidHom

namespace MonoidHom

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [CommGroup A] {H : Subgroup G}

/-- **Extension of characters with open kernel.** Let `G` be a commutative nonarchimedean group
and `A` a divisible commutative group. A character `χ` of a subgroup `H` of `G` with values in `A`
is the restriction of a character of `G` with open kernel if and only if the kernel of `χ` is
open in `H`. -/
theorem exists_domRestrict_eq_and_isOpen_ker_iff [IsRootableBy A ℕ] (χ : H →* A) :
    (∃ ψ : G →* A, ψ.domRestrict H = χ ∧ IsOpen (ψ.ker : Set G)) ↔
      IsOpen (χ.ker : Set H) := by
  refine ⟨?_, fun hχ ↦ ?_⟩
  · rintro ⟨ψ, rfl, hψ⟩
    rw [ker_domRestrict]
    exact H.subgroupOf_isOpen _ hψ
  -- An open subgroup `U` of `G` with `U ⊓ H` inside the kernel of `χ`.
  obtain ⟨t, ht, hmem⟩ := (mem_nhds_subtype _ _ _).mp (hχ.mem_nhds χ.ker.one_mem)
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean t ht
  -- Extend `χ` to `G`, then change it off `H` so that it becomes trivial on `U`.
  obtain ⟨ψ₀, hψ₀⟩ := exists_comp_eq_of_injective_of_isRootableBy H.subtype_injective χ
  obtain ⟨ψ, hUψ, hψ⟩ := exists_le_ker_and_eqOn_of_inf_le_ker (R := U) (U := H) ψ₀
    fun x hx ↦ by
      have h := mem_ker.mp
        (hmem (Set.mem_preimage.mpr (hU hx.1) : (⟨x, hx.2⟩ : H) ∈ Subtype.val ⁻¹' t))
      simpa using (DFunLike.congr_fun hψ₀ ⟨x, hx.2⟩).trans h
  refine ⟨ψ, ext fun x ↦ ?_, Subgroup.isOpen_mono hUψ U.isOpen⟩
  rw [domRestrict_apply, hψ x.property]
  exact DFunLike.congr_fun hψ₀ x

end MonoidHom

namespace ContinuousMonoidHom

variable {H G A : Type*} [Group H] [TopologicalSpace H] [CommGroup G] [TopologicalSpace G]
  [ContinuousConstSMul G G] [CommGroup A] [TopologicalSpace A] [ContinuousConstSMul A A]

/-- **Factorization of characters along a closed homomorphism.** Let `f : H → G` be a continuous
homomorphism to a commutative group that is a closed map with open image, and let `A` be a
divisible commutative group. A continuous character `χ : H → A` is of the form `ψ ∘ f`, for a
continuous character `ψ` of `G`, exactly when it is trivial on the kernel of `f`. -/
theorem exists_comp_eq_iff_ker_le_ker_of_isClosedMap [IsRootableBy A ℕ] (f : H →ₜ* G)
    (hf : IsClosedMap f) (hr : IsOpen (f.toMonoidHom.range : Set G)) (χ : H →ₜ* A) :
    (∃ ψ : G →ₜ* A, ψ.comp f = χ) ↔ f.toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    exact (congrArg ψ (MonoidHom.mem_ker.1 hx)).trans (map_one ψ)
  obtain ⟨ψ, hψ⟩ := (f.toMonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy χ.toMonoidHom).2 h
  refine ⟨⟨ψ, (ψ.continuous_iff_continuous_domRestrict_of_isOpen hr).2 ?_⟩,
    ContinuousMonoidHom.ext fun c ↦ DFunLike.congr_fun hψ c⟩
  -- `f` is a quotient map onto its range, so `ψ` is continuous there because `ψ ∘ f = χ` is.
  have hq : Topology.IsQuotientMap (Set.rangeFactorization f) :=
    (hf.codRestrict Set.mem_range_self).isQuotientMap f.continuous.rangeFactorization
      Set.rangeFactorization_surjective
  exact hq.continuous_iff.2 (χ.continuous.congr fun c ↦ (DFunLike.congr_fun hψ c).symm)

end ContinuousMonoidHom
