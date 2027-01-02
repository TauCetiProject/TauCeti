/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.RepresentationTheory.GKModule.Schur
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Schur
import TauCeti.RepresentationTheory.Smooth.RestrictedProduct
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.Commute

/-!
# Spherical characters of a `(𝔤, K)`-module with a commuting group action

Let `M` be a `(𝔤, K)`-module over an algebraically closed field `k` with a commuting action `A` of a
group `G` which has a compact open subgroup, irreducible and admissible for the three actions
together. In the theory of automorphic forms `G` is the group of finite adelic points of a reductive
group, and `M` is an automorphic representation. Let `L` be one factor of `G`, such as the group of
points over the completion at a finite place, and `U` a compact open subgroup of `L`, of invertible
pro-order in `k` (automatic in characteristic zero), for which the Hecke algebra of `(L, U)` is
commutative.

If `U` fixes a nonzero vector of `M`, then the Hecke algebra acts on **all** `U`-fixed vectors of
`M` through one character. The space of these vectors is usually of infinite dimension, since it
also carries the action of the other factors of `G`, and no decomposition of `M` as a tensor product
is used. For a restricted product `G` of groups `L i` with respect to such subgroups `U i`, every
vector is fixed by almost all the `U i`, so these characters exist for almost all `i`.

By `Representation.HasSphericalCharacter.of_injective` the character is that of every subspace of
`M` which is stable under `L` and has a nonzero `U`-fixed vector. In particular it is the character
of the local factor of `M` at the given place.

The proof has two steps. Since `k` is algebraically closed, a Hecke operator `T` has an eigenvector:
the vectors fixed by `U` and by a small compact open subgroup of `G` form an admissible
`(𝔤, K)`-module which is stable under `T`. Then `T` acts on all `U`-fixed vectors by the eigenvalue,
by a form of Schur's lemma for central Hecke operators
(`Representation.heckeOp_apply_eq_smul_of_mem_center`).

## Main results

* `TauCeti.GKModule.CommutingAction.IsAdmissible.exists_heckeOp_apply_eq_smul`: over an
  algebraically closed field, a Hecke operator of a factor of `G` has an eigenvector among the
  vectors fixed by `U`.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.existsUnique_hasSphericalCharacter`: the Hecke
  algebra of a factor of `G` acts through a unique character.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.existsUnique_hasSphericalCharacter_mulSingle` and
  `TauCeti.GKModule.CommutingAction.IsIrreducible.eventually_existsUnique_hasSphericalCharacter`:
  the case of a restricted product, at one factor and at almost all factors.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183.
* A. Borel, *Automorphic L-functions*, in the same volume, Part 2, 27–61, for the use of the
  characters at almost all places.
-/

public section

open Filter Representation
open scoped RestrictedProduct

namespace TauCeti.GKModule.CommutingAction

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {M : GKModule Ad V}

section Group

variable {G : Type*} [Group G] {A : CommutingAction M G} {L : Type*} [Group L] {φ : L →* G}
  {U : Subgroup L}

/-- A Hecke operator of a commuting action, as an endomorphism of the `(𝔤, K)`-module. Away from the
`U`-fixed vectors it depends on the representatives of the cosets of `U` chosen in `heckeOp`, and it
need not be multiplicative in `T` there. -/
private noncomputable def heckeHom (A : CommutingAction M L) (T : U.HeckeFunctionAlgebra k) :
    M.Hom M where
  toLinearMap := A.ρ.heckeOperator U T
  map_lie' {x v} := (heckeOperator_apply_map (ρ' := A.ρ) T.isHeckeFunction.finite_support
    (LieModule.toEnd k 𝔤 V x) (fun g _ v ↦ (A.map_lie g x v).symm) v).symm
  map_ρ a v := (heckeOperator_apply_map (ρ' := A.ρ) T.isHeckeFunction.finite_support (M.ρ a)
    (fun g _ v ↦ (A.map_ρ g a v).symm) v).symm

@[simp]
private theorem heckeHom_apply (A : CommutingAction M L) (T : U.HeckeFunctionAlgebra k) (v : V) :
    A.heckeHom T v = A.ρ.heckeOp U T v :=
  A.ρ.heckeOperator_apply_eq_heckeOp T.isHeckeFunction.finite_support v

/-- Let `v` be fixed by `U` and by `g : G`, and let `l₀ ∈ U` be such that `g * (φ l₀)⁻¹` commutes
with the image of `φ`. Then `g` fixes the images of `v` under the Hecke algebra of `(L, U)`. -/
private theorem apply_heckeOp_eq_self {g : G} {l₀ : L} (hl₀ : l₀ ∈ U)
    (hg : ∀ l, Commute (g * (φ l₀)⁻¹) (φ l)) (T : U.HeckeFunctionAlgebra k) {v : V}
    (hv : v ∈ weightSpace ((A.comp φ).ρ.comp U.subtype) 1) (hgv : A.ρ g v = v) :
    A.ρ g ((A.comp φ).ρ.heckeOp U T v) = (A.comp φ).ρ.heckeOp U T v := by
  have hφg {y : V} (hy : y ∈ weightSpace ((A.comp φ).ρ.comp U.subtype) 1) :
      A.ρ (g * (φ l₀)⁻¹) y = A.ρ g y := by
    rw [map_mul, mul_apply_eq_comp, ← map_inv]
    exact congrArg (A.ρ g) (by simpa only [comp_ρ, MonoidHom.comp_apply] using
      mem_weightSpace_comp_subgroup_subtype_one_iff.1 hy _ (U.inv_mem hl₀))
  let F : IntertwiningMap (A.comp φ).ρ (A.comp φ).ρ := ⟨A.ρ (g * (φ l₀)⁻¹), fun l ↦ by
    rw [comp_ρ]
    exact ((hg l).map A.ρ).eq⟩
  have hTv := ((A.comp φ).ρ.heckeAction U T ⟨v, hv⟩).property
  rw [coe_heckeAction_apply] at hTv
  exact (hφg hTv).symm.trans ((F.apply_heckeOp T v).trans (congrArg _ ((hφg hv).trans hgv)))

/-- **Hecke operators have eigenvectors.** Let `k` be algebraically closed, let `G` have a compact
open subgroup, and let `M` be admissible for the joint action of `𝔤`, `K` and `G`. Let `φ : L →* G`
and `p : G →* L` be such that `g * (φ (p g))⁻¹` commutes with the image of `φ` for every `g`, as for
the inclusion of a direct factor and the projection to it. Let `U` be a subgroup of `L` with open
preimage under `p`. If `U` fixes a nonzero vector of `M`, then every element of the Hecke algebra of
`(L, U)` has an eigenvector among the vectors fixed by `U`. No irreducibility is assumed. -/
theorem IsAdmissible.exists_heckeOp_apply_eq_smul [IsAlgClosed k] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (hadm : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) {p : G →* L}
    (hp : IsOpen (U.comap p : Set G)) (hφp : ∀ g l, Commute (g * (φ (p g))⁻¹) (φ l))
    (hn : Nontrivial (weightSpace ((A.comp φ).ρ.comp U.subtype) 1))
    (T : U.HeckeFunctionAlgebra k) :
    ∃ (c : k) (v : V), v ∈ weightSpace ((A.comp φ).ρ.comp U.subtype) 1 ∧ v ≠ 0 ∧
      (A.comp φ).ρ.heckeOp U T v = c • v := by
  have := hadm.isSmooth
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Submodule.nontrivial_iff_ne_bot.1 hn)
  obtain ⟨J₀, hJ₀⟩ := hG
  obtain ⟨J, ⟨hJ, -⟩, hJx⟩ := OpenSubgroup.isCoinitial_isCompact_and_le hJ₀
    (⟨A.ρ.stabilizer x, IsSmooth.isOpen_stabilizer x⟩ ⊓ ⟨U.comap p, hp⟩)
  -- `N` is the space of vectors fixed by `J` and by `U`. It is admissible and nonzero.
  let N : GKSubmodule M := A.invariants J.toSubgroup ⊓ (A.comp φ).invariants U
  have mem_N {y : V} : y ∈ N ↔ (∀ g ∈ J, A.ρ g y = y) ∧
      y ∈ weightSpace ((A.comp φ).ρ.comp U.subtype) 1 := by
    rw [mem_weightSpace_comp_subgroup_subtype_one_iff]
    simp [N, GKSubmodule.mem_inf]
  have : Nontrivial N.toLieSubmodule :=
    ⟨⟨x, mem_N.2 ⟨fun g hg ↦ mem_stabilizer.1 (hJx hg).1, hx⟩⟩, 0,
      fun h ↦ hx0 (congrArg Subtype.val h)⟩
  have hfin : (M.submodule N).ρ.HasFiniteMultiplicities := by
    refine (hadm.hasFiniteMultiplicities_invariants J hJ).of_injective
      ((N.incl.codRestrict (A.invariants J.toSubgroup) fun v ↦ ?_).toIntertwiningMap) ?_
    · rw [GKSubmodule.coe_incl]
      exact (GKSubmodule.mem_inf.1 v.property).1
    · intro v w h
      rw [Hom.coe_toIntertwiningMap] at h
      simpa only [Hom.codRestrict_apply_coe, GKSubmodule.coe_incl, SetLike.coe_eq_coe]
        using congrArg Subtype.val h
  have hN (v : N.toLieSubmodule) : ((A.comp φ).heckeHom T).comp N.incl v ∈ N := by
    obtain ⟨hvJ, hvU⟩ := mem_N.1 v.property
    have hTv := ((A.comp φ).ρ.heckeAction U T ⟨v, hvU⟩).property
    rw [coe_heckeAction_apply] at hTv
    rw [Hom.comp_apply, GKSubmodule.coe_incl, heckeHom_apply]
    exact mem_N.2 ⟨fun g hg ↦
      apply_heckeOp_eq_self (φ := φ) (hJx hg).2 (hφp g) T hvU (hvJ g hg), hTv⟩
  obtain ⟨c, w, hw, hTw⟩ := exists_ne_zero_apply_eq_smul hfin
    (((A.comp φ).heckeHom T).comp N.incl |>.codRestrict N hN)
  refine ⟨c, w, (mem_N.1 w.property).2, fun h ↦ hw (Subtype.ext h), ?_⟩
  simpa using congrArg Subtype.val hTw

/-- **The Hecke algebra of a factor of `G` acts through a unique character.** Let `k` be
algebraically closed, let `G` have a compact open subgroup, and let `M` be irreducible and
admissible for the joint action of `𝔤`, `K` and `G`. Let `φ : L →* G` and `p : G →* L` be such that
`g * (φ (p g))⁻¹` commutes with the image of `φ` for every `g`, as for the inclusion of a direct
factor and the projection to it. Let `U` be a compact open subgroup of `L`, of invertible pro-order
in `k` (automatic in characteristic zero), with commutative Hecke algebra and with open preimage
under `p` (automatic for continuous `p`). If `U` fixes a nonzero vector of `M`, then the Hecke
algebra of `(L, U)` acts on all `U`-fixed vectors of `M` through a unique character. -/
theorem IsIrreducible.existsUnique_hasSphericalCharacter [IsAlgClosed k] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [TopologicalSpace L] [SeparatelyContinuousMul L]
    (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) {p : G →* L}
    (hp : IsOpen (U.comap p : Set G)) (hφp : ∀ g l, Commute (g * (φ (p g))⁻¹) (φ l))
    [CompactSpace U] (hU : IsOpen (U : Set L)) (hU' : HasUnitProOrder k U)
    [IsMulCommutative (U.HeckeFunctionAlgebra k)]
    (hn : Nontrivial (weightSpace ((A.comp φ).ρ.comp U.subtype) 1)) :
    ∃! χ : U.HeckeFunctionAlgebra k →ₐ[k] k, (A.comp φ).ρ.HasSphericalCharacter U χ := by
  let f : 𝔤 ⊕ K ⊕ {y : G // ∀ l, Commute y (φ l)} → Module.End k V :=
    A.operator ∘ Sum.map id (Sum.map id Subtype.val)
  refine existsUnique_hasSphericalCharacter_of_forall_exists_eigenvector (f := f) hU hU'
    (fun i l ↦ ?_) (fun W hW hfW hW0 ↦ (isIrreducible_iff_operator.1 hA).2 W (fun i v hv ↦ ?_) hW0)
    (hadm.exists_heckeOp_apply_eq_smul hG hp hφp hn)
  · obtain x | a | y := i
    · exact LinearMap.ext fun v ↦ by simp [f, A.map_lie]
    · exact LinearMap.ext fun v ↦ by simp [f, A.map_ρ]
    · simpa [f] using (y.property l).map A.ρ
  · obtain x | a | g := i
    · exact hfW (.inl x) v hv
    · exact hfW (.inr (.inl a)) v hv
    · have h := hfW (.inr (.inr ⟨g * (φ (p g))⁻¹, hφp g⟩)) _ (hW (p g) v hv)
      simpa [f, ← mul_apply_eq_comp, ← map_mul] using h

end Group

section RestrictedProduct

variable [IsAlgClosed k] {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {A : CommutingAction M G} {ι : Type*} [DecidableEq ι] {L : ι → Type*} [∀ i, Group (L i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, SeparatelyContinuousMul (L i)] {U : ∀ i, Subgroup (L i)}

/-- **The spherical character of one factor of a restricted product.** Let `k` be algebraically
closed, let `G` have a compact open subgroup and be identified by `e` with the restricted product of
the groups `L i` with respect to subgroups `U i`, and let `M` be irreducible and admissible for the
joint action of `𝔤`, `K` and `G`. If `U i` is compact open, of invertible pro-order in `k`
(automatic in characteristic zero), has a commutative Hecke algebra and fixes a nonzero vector of
`M`, then the Hecke algebra of `(L i, U i)` acts on the `U i`-fixed vectors of `M` through a unique
character. -/
theorem IsIrreducible.existsUnique_hasSphericalCharacter_mulSingle (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    (e : G ≃ₜ* Πʳ i, [L i, U i]) {i : ι} [CompactSpace (U i)] (hUo : IsOpen (U i : Set (L i)))
    (hU : HasUnitProOrder k (U i)) [IsMulCommutative ((U i).HeckeFunctionAlgebra k)]
    (hn : Nontrivial (weightSpace ((A.comp ((e.symm : (Πʳ i, [L i, U i]) →* G).comp
      (RestrictedProduct.mulSingleMonoidHom U i))).ρ.comp (U i).subtype) 1)) :
    ∃! χ : (U i).HeckeFunctionAlgebra k →ₐ[k] k,
      (A.comp ((e.symm : (Πʳ i, [L i, U i]) →* G).comp
        (RestrictedProduct.mulSingleMonoidHom U i))).ρ.HasSphericalCharacter (U i) χ := by
  refine hA.existsUnique_hasSphericalCharacter hadm hG
    (p := (RestrictedProduct.evalMonoidHom L i).comp (e : G →* Πʳ i, [L i, U i]))
    (hUo.preimage ((RestrictedProduct.continuous_eval i).comp e.continuous)) (fun g l ↦ ?_)
    hUo hU hn
  have h : Commute (e g * (RestrictedProduct.mulSingle U i (e g i))⁻¹)
      (RestrictedProduct.mulSingle U i l) :=
    RestrictedProduct.commute_mulSingle_of_apply_eq_one (by simp) l
  simpa using h.map e.symm

/-- **Spherical characters exist at almost all factors.** Let `k` be algebraically closed, let `G`
have a compact open subgroup and be identified by `e` with the restricted product of the groups
`L i` with respect to subgroups `U i`, and let `M` be irreducible and admissible for the joint
action of `𝔤`, `K` and `G`. If almost all the `U i` are compact open, of invertible pro-order in `k`
(automatic in characteristic zero), with commutative Hecke algebra, then for almost all `i` the
Hecke algebra of `(L i, U i)` acts on the `U i`-fixed vectors of `M`, which are not all zero,
through a unique character. -/
theorem IsIrreducible.eventually_existsUnique_hasSphericalCharacter (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    (e : G ≃ₜ* Πʳ i, [L i, U i]) (hUo : ∀ᶠ i in cofinite, IsOpen (U i : Set (L i)))
    (hUc : ∀ᶠ i in cofinite, CompactSpace (U i)) (hU : ∀ᶠ i in cofinite, HasUnitProOrder k (U i))
    (hcomm : ∀ᶠ i in cofinite, IsMulCommutative ((U i).HeckeFunctionAlgebra k)) :
    ∀ᶠ i in cofinite, ∃! χ : (U i).HeckeFunctionAlgebra k →ₐ[k] k,
      (A.comp ((e.symm : (Πʳ i, [L i, U i]) →* G).comp
        (RestrictedProduct.mulSingleMonoidHom U i))).ρ.HasSphericalCharacter (U i) χ := by
  have := hA.nontrivial
  have := hadm.isSmooth
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let τ : Representation k (Πʳ i, [L i, U i]) V := A.ρ.comp (e.symm : (Πʳ i, [L i, U i]) →* G)
  have : IsSmooth τ := IsSmooth.comp e.symm.continuous
  filter_upwards [hUo, hUc, hU, hcomm, τ.eventually_forall_mem_apply_mulSingle_eq_self v]
    with i hio _ hi _ hvi
  refine hA.existsUnique_hasSphericalCharacter_mulSingle hadm hG e hio hi <|
    Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨v,
      mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun g hg ↦ by simpa [τ] using hvi g hg, hv⟩)

end RestrictedProduct

end TauCeti.GKModule.CommutingAction
