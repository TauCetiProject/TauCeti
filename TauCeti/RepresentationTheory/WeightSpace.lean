/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.RepresentationTheory.Coset
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The subspace on which a representation acts through a character

For a representation `ρ` of a monoid `G` on `V` and a character `c : G →* k`, the vectors `v` with
`ρ g v = c g • v` for every `g` form a `G`-stable submodule `ρ.weightSpace c`; over a ring it is
the intersection of the eigenspaces of the `ρ g` for the eigenvalues `c g`. For a group `G` and
`c = 1` it is the subspace of invariants. Restricting `ρ` to a subgroup `K` gives the level spaces
`Representation.weightSpace (ρ.comp K.subtype) χ` of the theory of Hecke operators.
The name follows Mathlib's `LieModule.weightSpace`, the same intersection of eigenspaces for a Lie
module. `TauCeti.weightSpace` is the analogous space for the diagonal torus of a representation of
`GL n k`, indexed by integer weights.

Over a field, with `V` finite-dimensional, the trace of `ρ g` splits along this subspace as
`dim (ρ.weightSpace c) * c g` plus the trace of the induced action on the quotient.

Let `red : G →* Q` be a reduction homomorphism, `H ≤ Q` a subgroup, and `χ` a scalar
character of `H`. The weight space for the restriction to `red⁻¹(H)` and the pullback of `χ`
consists of the vectors on which each element above `H` acts by the character of its reduction.

If inverse conjugation by an element of `Q` preserves `H` and `χ`, every lift induces the same
endomorphism of this weight space. A monoid mapping into these elements acts on the weight space
provided each element of its image lifts through `red`. The resulting representation is
`Representation.weightSpaceLift`.

## Main definitions

* `Representation.weightSpace ρ c`: the vectors on which `G` acts through `c`.
* `Representation.weightSpaceLift`: the action by lifts on the pulled-back weight space.
* `Representation.weightSpaceSubgroupLift`: the same action on the `χK`-vectors of the image in `G`
  of the inverse image of `H` under a reduction `K₀ →* Q` of a subgroup `K₀`
  (`Representation.weightSpace_comp_subtype_eq_weightSpace_comp_subgroupComap`).
* `Representation.quotientToKerInvariants`: the quotient representation on kernel invariants induced
  by a surjective homomorphism from a subgroup.
* `Representation.kerInvariantsInf`: the kernel invariants in a subrepresentation, as a
  subrepresentation of `Representation.quotientToKerInvariants`.

## Main results

* `Representation.mem_weightSpace`: membership is the equation `ρ g v = c g • v` for every `g`.
* `Representation.exists_mem_weightSpace_of_forall_exists_apply_eq_smul`: over a domain, a common
  eigenvector in a torsion-free module lies in a weight space. In particular, a monoid moving
  a vector by multiples of itself acts on it through a character
  (`Representation.exists_character_of_sub_mem_span_singleton`).
* `Representation.forall_pow_eq_one_iff_card_dvd_of_fixed_basis_compl`: for a faithful action
  fixing the complement of an eigenline, a power of its character is trivial exactly when the
  group order divides the exponent. This determines the invariant powers for tame inertia.
* `Representation.weightSpace_eq_iInf_eigenspace`: over a ring, `ρ.weightSpace c` is the
  intersection of the eigenspaces of the `ρ g` for the eigenvalues `c g`.
* `Representation.weightSpace_one`: for a group `G`, the trivial character cuts out the invariants.
* `Representation.weightSpace_le_comap`: `ρ.weightSpace c` is `G`-stable.
* `Representation.weightSpace_prod`, `Representation.mem_weightSpace_directSum`: the weight space
  of a product or a direct sum is computed componentwise.
* `Representation.Equiv.apply_mem_weightSpace_iff`: an equivalence of representations preserves
  and reflects weight vectors; `Representation.weightSpace_eq_bot_iff_of_equiv`: equivalent
  representations have nonzero weight vectors of the same weights.
* `Representation.map_mem_weightSpace_of_commute`: a linear map commuting with every `ρ g`
  preserves `ρ.weightSpace c`.
* `Representation.linearCharacter_eq_one_of_apply_eq_self`: an element fixing a nonzero vector on
  which it acts through a linear character lies in the kernel of that character.
* `Representation.weightSpace_comp_map_subtype`: the weight space of `ρ` restricted to `K.map f`
  equals the weight space of `ρ.comp f` restricted to `K`.
* `Representation.mem_weightSpace_comp_subtype_one_iff`: a vector is fixed by a submonoid `K`
  if and only if every element of `K` fixes it.
* `Representation.weightSpace_le_weightSpace_comp_of_le_comap`: if `L₀ ≤ L.comap a`, then the
  weight space of `ρ` on `L` for `χ` embeds into that of `ρ.comp a` on `L₀` for the pullback of
  `χ`.
* `Subrepresentation.mem_weightSpace_toRepresentation_iff`: a vector of a subrepresentation lies
  in a restricted weight space if and only if its ambient coercion does.
* `Subrepresentation.weightSpaceInclusion`, `Subrepresentation.coe_weightSpaceInclusion`,
  `Subrepresentation.weightSpaceInclusion_injective`: the canonical injective linear inclusion
  from a subrepresentation's restricted weight space into the ambient restricted weight space.
* `Subrepresentation.isNoetherian_weightSpace_toRepresentation`,
  `Subrepresentation.isNoetherian_invariants_toRepresentation`: restricted weight spaces and
  invariants of a subrepresentation are noetherian whenever the ambient ones are.
* `Representation.weightSpace_comp_toSubmonoid_subtype`: restricting to `K.toSubmonoid` gives
  the same weight space as restricting to `K`.
* `Representation.mem_weightSpace_comp_subgroup_subtype_one_iff`: a vector is fixed by a subgroup
  `K` if and only if every element of `K` fixes it.
* `Representation.weightSpace_eq_inf_of_retraction`: for a retraction `r ∘ a = id` with
  `L₀ ≤ L.comap a` and `L ≤ L₀.comap r`, `V^L = V^{L₀} ⊓ V^{r.ker ⊓ L}`.
* `Representation.trace_eq_finrank_weightSpace_mul_add`: the splitting of the trace.
* `Representation.mem_weightSpace_comp_subgroupComap_iff`: membership in the
  pulled-back weight space in terms of arbitrary lifts.

## References

The lift action and its two supporting lemmas generalize `New.levelRep`,
`New.apply_liftResidue_eq`, and `New.map_liftResidue_mem_levelSpace` in the `rh-new`
development (`src/Lib/Adelic/Unitary/CongruenceLevels.lean`).
`Representation.weightSpace_eq_inf_of_retraction` is adapted and generalized from the retraction
splitting in `New.isCommutingHeckeFamily_of_isLocalRetraction` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
`Representation.quotientToKerInvariants` and its supporting lemmas adapt the quotient representation
in `New.exists_representation_heckeFun_inflateConj`
(`src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` of `grh-lean`,
https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module

namespace Representation

section Basic

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The vectors on which the representation `ρ` acts through the character `c`. -/
def weightSpace (ρ : Representation k G V) (c : G →* k) : Submodule k V :=
  ⨅ g, (ρ g).eqLocus (c g • LinearMap.id)

/-- Membership in a weight space means every monoid element acts by its character value. -/
@[simp]
theorem mem_weightSpace {ρ : Representation k G V} {c : G →* k} {v : V} :
    v ∈ ρ.weightSpace c ↔ ∀ g, ρ g v = c g • v := by
  simp [weightSpace]

/-- A common eigenvector lies in a weight space. For the zero vector we take the trivial
character. -/
theorem exists_mem_weightSpace_of_forall_exists_apply_eq_smul
    {k V : Type*} [CommRing k] [IsDomain k] [AddCommGroup V] [Module k V]
    [Module.IsTorsionFree k V] (ρ : Representation k G V) {v : V}
    (hv : ∀ g, ∃ c : k, ρ g v = c • v) : ∃ c : G →* k, v ∈ ρ.weightSpace c := by
  by_cases hv0 : v = 0
  · exact ⟨1, hv0 ▸ zero_mem _⟩
  choose c hc using hv
  have hmem (g : G) : v ∈ Module.End.eigenspace (ρ g) (c g) :=
    Module.End.mem_eigenspace_iff.mpr (hc g)
  exact ⟨{ toFun := c
           map_one' := MonoidHom.eigenvalue_one_of_jointEigenvector ρ c v hv0 hmem
           map_mul' := MonoidHom.eigenvalue_mul_of_jointEigenvector ρ c v hv0 hmem },
    mem_weightSpace.mpr hc⟩

/-- If each monoid element moves `ℓ` by a multiple of itself, it acts on `ℓ` by a character. -/
theorem exists_character_of_sub_mem_span_singleton
    {K M : Type*} [CommRing K] [IsDomain K] [AddCommGroup M] [Module K M]
    [Module.IsTorsionFree K M] (τ : Representation K G M)
    {ℓ : M} (hτ : ∀ g, ℓ - τ g ℓ ∈ K ∙ ℓ) :
    ∃ χ : G →* K, ∀ g, τ g ℓ = χ g • ℓ := by
  obtain ⟨χ, hχ⟩ := τ.exists_mem_weightSpace_of_forall_exists_apply_eq_smul (v := ℓ) fun g ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hτ g)
    exact ⟨1 - c, by rw [sub_smul, one_smul, hc, sub_sub_cancel]⟩
  exact ⟨χ, mem_weightSpace.mp hχ⟩

section

variable {R I M n : Type*} [CommRing R] [IsDomain R] [Group I] [AddCommGroup M] [Module R M]

open Module

/-- Let the group `I` act faithfully on `M`, by scalars `χ g` on a basis vector `ℓ` and trivially on
the other vectors of the basis. For `e = |I|`, `χ ^ k = 1` exactly when
`e` divides `k`. -/
theorem forall_pow_eq_one_iff_card_dvd_of_fixed_basis_compl
    (τ : Representation R I M) (hinj : Function.Injective τ)
    {ℓ : M} {b : Basis n R M} {i₀ : n}
    (hb : b i₀ = ℓ) (hfix : ∀ g, ∀ i ≠ i₀, τ g (b i) = b i) {χ : I →* R}
    (hχ : ∀ g, τ g ℓ = χ g • ℓ) (k : ℕ) : (∀ g, χ g ^ k = 1) ↔ Nat.card I ∣ k := by
  have hinjχ : Function.Injective χ := by
    intro g h he
    apply hinj
    apply b.ext
    intro i
    by_cases hi : i = i₀
    · rw [hi, hb, hχ, hχ, he]
    · rw [hfix _ i hi, hfix _ i hi]
  constructor
  · intro hk
    by_cases h : k = 0
    · simp [h]
    have : Finite I := Finite.of_injective
      (fun g ↦ (⟨χ g, (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero h) 1).2 (hk g)⟩ :
        Polynomial.nthRootsFinset k (1 : R))) (fun _ _ he ↦ hinjχ (congrArg Subtype.val he))
    have : IsCyclic I := isCyclic_of_injective_ringHom χ hinjχ
    rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    exact fun g ↦ (map_eq_one_iff χ hinjχ).1 (by rw [map_pow, hk])
  · rintro ⟨j, rfl⟩ g
    rw [pow_mul, ← map_pow, pow_card_eq_one', map_one, one_pow]

end

/-- Over a ring, `ρ.weightSpace c` is the intersection of the eigenspaces of the `ρ g` for the
eigenvalues `c g`. -/
theorem weightSpace_eq_iInf_eigenspace {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (c : G →* k) :
    ρ.weightSpace c = ⨅ g, Module.End.eigenspace (ρ g) (c g) := by
  ext
  simp

/-- For a group, the subspace on which `ρ` acts through the trivial character is the subspace of
invariants. -/
@[simp]
theorem weightSpace_one {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    ρ.weightSpace 1 = ρ.invariants := by
  ext
  simp

/-- The subspace on which `ρ` acts through a character is `G`-stable. -/
theorem weightSpace_le_comap (ρ : Representation k G V) (c : G →* k) (h : G) :
    ρ.weightSpace c ≤ (ρ.weightSpace c).comap (ρ h) := by
  intro v hv
  rw [Submodule.mem_comap, mem_weightSpace]
  rw [mem_weightSpace] at hv
  intro g
  rw [← mul_apply_eq_comp, ← map_mul, hv, hv, map_mul, mul_smul]

/-- The vectors of a product on which `G` acts through `c` are the pairs of such vectors. -/
@[simp]
theorem weightSpace_prod {W : Type*} [AddCommMonoid W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) (c : G →* k) :
    (ρ.prod σ).weightSpace c = (ρ.weightSpace c).prod (σ.weightSpace c) := by
  ext ⟨v, w⟩
  simp [Prod.ext_iff, forall_and]

/-- A vector of a direct sum lies in the subspace on which `G` acts through `c` exactly when each
of its components does. -/
theorem mem_weightSpace_directSum {ι : Type*} {W : ι → Type*} [∀ i, AddCommMonoid (W i)]
    [∀ i, Module k (W i)] (ρ : ∀ i, Representation k G (W i)) {c : G →* k}
    {x : DirectSum ι W} :
    x ∈ (directSum ρ).weightSpace c ↔ ∀ i, x i ∈ (ρ i).weightSpace c := by
  simp only [mem_weightSpace, directSum_apply, DirectSum.ext_iff, DirectSum.lmap_apply,
    DirectSum.smul_apply]
  exact forall_comm

/-- An equivalence of representations carries a vector on which `G` acts through `c` to a vector
on which `G` acts through `c`, and only such vectors. -/
theorem Equiv.apply_mem_weightSpace_iff {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) {c : G →* k} {v : V} :
    e v ∈ σ.weightSpace c ↔ v ∈ ρ.weightSpace c := by
  simp only [mem_weightSpace]
  refine forall_congr' fun g ↦ ?_
  have h : σ g (e v) = e (ρ g v) :=
    (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v).symm
  rw [h, ← map_smul, (EquivLike.injective e).eq_iff]

/-- Equivalent representations have a nonzero vector on which `G` acts through `c` together. -/
theorem weightSpace_eq_bot_iff_of_equiv {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) {c : G →* k} :
    ρ.weightSpace c = ⊥ ↔ σ.weightSpace c = ⊥ := by
  simp only [Submodule.eq_bot_iff]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← e.apply_symm_apply w] at hw ⊢
    rw [h _ (e.apply_mem_weightSpace_iff.mp hw), map_zero]
  · exact (map_eq_zero_iff e (EquivLike.injective e)).mp (h _ (e.apply_mem_weightSpace_iff.mpr hv))

/-- A linear map commuting with every `ρ g` preserves the subspace on which `ρ` acts through `c`. -/
theorem map_mem_weightSpace_of_commute {ρ : Representation k G V} {c : G →* k} {v : V}
    {a : Module.End k V} (hv : v ∈ ρ.weightSpace c) (h_comm : ∀ g, Commute (ρ g) a) :
    a v ∈ ρ.weightSpace c := mem_weightSpace.mpr fun g ↦ by
  rw [(h_comm g).apply_apply, mem_weightSpace.mp hv g, map_smul]

/-- An element fixing a nonzero vector on which it acts by the value of a character lies in the
kernel of the character. -/
theorem linearCharacter_eq_one_of_apply_eq_self {B M : Type*} [CommRing B] [IsDomain B]
    [AddCommGroup M] [Module B M] [Module.IsTorsionFree B M] {τ : Representation B G M}
    {χ : G →* Bˣ} {m : M} (hm : m ≠ 0) {g : G} (hχ : τ g m = (χ g : B) • m) (hg : τ g m = m) :
    χ g = 1 :=
  Units.ext (smul_left_injective B hm ((hχ.symm.trans hg).trans (one_smul B m).symm))

/-- The trace of `ρ g` splits along the vectors on which `G` acts through `c`. -/
theorem trace_eq_finrank_weightSpace_mul_add {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (c : G →* F) (g : G) :
    LinearMap.trace F V (ρ g) = finrank F (ρ.weightSpace c) * c g +
      LinearMap.trace F _ (ρ.quotient _ (weightSpace_le_comap ρ c) g) := by
  have hU (v) (hv : v ∈ ρ.weightSpace c) : ρ g v ∈ ρ.weightSpace c := weightSpace_le_comap ρ c g hv
  have hres : (ρ g).restrict hU = c g • LinearMap.id := by
    ext ⟨v, hv⟩
    simp [LinearMap.restrict_apply, (mem_weightSpace.mp hv) g]
  rw [LinearMap.trace_eq_add_of_exact (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _) (fN := (ρ g).restrict hU)
    (fQ := ρ.quotient _ (weightSpace_le_comap ρ c) g) (by ext; simp) (by ext; simp), hres,
    map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

/-- For a monoid homomorphism `f : H →* G` and a submonoid `K` of `H`, the weight space of `ρ`
restricted to `K.map f` equals the weight space of `ρ.comp f` restricted to `K`. -/
theorem weightSpace_comp_map_subtype {H : Type*} [Monoid H] (ρ : Representation k G V)
    (c : G →* k) (f : H →* G) (K : Submonoid H) :
    weightSpace (ρ.comp (K.map f).subtype) (c.comp (K.map f).subtype) =
      weightSpace ((ρ.comp f).comp K.subtype) ((c.comp f).comp K.subtype) := by
  ext v
  simp only [mem_weightSpace, MonoidHom.comp_apply, Submonoid.coe_subtype, Subtype.forall,
    Submonoid.mem_map]
  exact ⟨fun h x hx ↦ h (f x) ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hfx⟩ ↦ hfx ▸ h x hx⟩

/-- For a monoid homomorphism `f : H →* G` and a submonoid `K` of `H`, the `K.map f`-fixed vectors
of `ρ` coincide with the `K`-fixed vectors of `ρ.comp f`. -/
@[simp]
theorem weightSpace_comp_map_subtype_one {H : Type*} [Monoid H] (ρ : Representation k G V)
    (f : H →* G) (K : Submonoid H) :
    weightSpace (ρ.comp (K.map f).subtype) 1 = weightSpace ((ρ.comp f).comp K.subtype) 1 := by
  simpa only [MonoidHom.one_comp] using weightSpace_comp_map_subtype ρ 1 f K

/-- A vector is fixed by a submonoid `K` if and only if every element of `K` fixes it. -/
theorem mem_weightSpace_comp_subtype_one_iff {ρ : Representation k G V} {K : Submonoid G}
    {v : V} :
    v ∈ weightSpace (ρ.comp K.subtype) 1 ↔ ∀ g ∈ K, ρ g v = v := by
  simp [mem_weightSpace]

/-- A vector of a subrepresentation `S` lies in the weight space of the restricted representation
`S.toRepresentation.comp f` for a character `c` if and only if its coercion to the ambient
module lies in the weight space of `ρ.comp f` for `c`. -/
theorem _root_.Subrepresentation.mem_weightSpace_toRepresentation_iff {H : Type*} [Monoid H]
    {ρ : Representation k G V} {S : Subrepresentation ρ} {f : H →* G} {c : H →* k}
    {x : S.toSubmodule} :
    x ∈ weightSpace (S.toRepresentation.comp f) c ↔ (x : V) ∈ weightSpace (ρ.comp f) c := by
  simp only [mem_weightSpace, MonoidHom.comp_apply, Subtype.ext_iff,
    Subrepresentation.coe_toRepresentation_apply, Submodule.coe_smul]

/-- The canonical linear inclusion from a restricted weight space of a subrepresentation into the
ambient restricted weight space. -/
def _root_.Subrepresentation.weightSpaceInclusion {H : Type*} [Monoid H]
    {ρ : Representation k G V} (S : Subrepresentation ρ) (f : H →* G) (c : H →* k) :
    weightSpace (S.toRepresentation.comp f) c →ₗ[k] weightSpace (ρ.comp f) c :=
  LinearMap.restrict S.toSubmodule.subtype fun _ hx ↦
    Subrepresentation.mem_weightSpace_toRepresentation_iff.mp hx

/-- Applying `Subrepresentation.weightSpaceInclusion` forgets the subrepresentation membership. -/
@[simp]
theorem _root_.Subrepresentation.coe_weightSpaceInclusion {H : Type*} [Monoid H]
    {ρ : Representation k G V} (S : Subrepresentation ρ) (f : H →* G) (c : H →* k)
    (x : weightSpace (S.toRepresentation.comp f) c) :
    (S.weightSpaceInclusion f c x : V) = x.val := by
  rfl

/-- The inclusion of a subrepresentation's restricted weight space into the ambient restricted
weight space is injective. -/
theorem _root_.Subrepresentation.weightSpaceInclusion_injective {H : Type*} [Monoid H]
    {ρ : Representation k G V} (S : Subrepresentation ρ) (f : H →* G) (c : H →* k) :
    Function.Injective (S.weightSpaceInclusion f c) :=
  (Set.MapsTo.restrict_inj (f := S.toSubmodule.subtype)
    (fun _ hx ↦ Subrepresentation.mem_weightSpace_toRepresentation_iff.mp hx)).mpr
    S.toSubmodule.injective_subtype.injOn

/-- A restricted weight space of a subrepresentation is noetherian whenever the ambient restricted
weight space is noetherian. -/
instance _root_.Subrepresentation.isNoetherian_weightSpace_toRepresentation {H : Type*} [Monoid H]
    {ρ : Representation k G V} (S : Subrepresentation ρ) (f : H →* G) (c : H →* k)
    [IsNoetherian k (weightSpace (ρ.comp f) c)] :
    IsNoetherian k (weightSpace (S.toRepresentation.comp f) c) :=
  isNoetherian_of_injective (S.weightSpaceInclusion f c) (S.weightSpaceInclusion_injective f c)

/-- The invariants of a restricted subrepresentation are noetherian whenever the ambient restricted
invariants are noetherian. -/
instance _root_.Subrepresentation.isNoetherian_invariants_toRepresentation {k G H V : Type*}
    [CommRing k] [Monoid G] [Group H] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (S : Subrepresentation ρ) (f : H →* G)
    [IsNoetherian k (invariants (ρ.comp f))] :
    IsNoetherian k (invariants (S.toRepresentation.comp f)) := by
  rw [← weightSpace_one] at *
  infer_instance

/-- If `L₀ ≤ L.comap a`, then every vector on which `L` acts through `χ` is acted on by `L₀`
(via `ρ.comp a`) through the pullback character `χ` restricted along `a`. -/
theorem weightSpace_le_weightSpace_comp_of_le_comap {H : Type*} [Monoid H]
    (ρ : Representation k G V) {a : H →* G} {L : Submonoid G} {L₀ : Submonoid H}
    (hL₀ : L₀ ≤ L.comap a) (χ : L →* k) :
    weightSpace (ρ.comp L.subtype) χ ≤
      weightSpace ((ρ.comp a).comp L₀.subtype)
        (χ.comp ((a.comp L₀.subtype).codRestrict L fun x ↦ hL₀ x.property)) := by
  intro v hv
  refine mem_weightSpace.mpr fun h ↦ ?_
  exact mem_weightSpace.mp hv ((a.comp L₀.subtype).codRestrict L (fun x ↦ hL₀ x.property) h)

end Basic

section Subgroup

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- For a subgroup `K`, restricting a representation and a character to `K.toSubmonoid` gives
the same weight space as restricting them to `K`. -/
theorem weightSpace_comp_toSubmonoid_subtype (ρ : Representation k G V) (c : G →* k)
    (K : Subgroup G) :
    weightSpace (ρ.comp K.toSubmonoid.subtype) (c.comp K.toSubmonoid.subtype) =
      weightSpace (ρ.comp K.subtype) (c.comp K.subtype) := by
  ext v
  simp only [mem_weightSpace, MonoidHom.comp_apply, Submonoid.coe_subtype, Subgroup.coe_subtype,
    Subtype.forall, Subgroup.mem_toSubmonoid]

/-- For a subgroup `K`, the `K.toSubmonoid`-fixed vectors coincide with the `K`-fixed vectors. -/
@[simp]
theorem weightSpace_comp_toSubmonoid_subtype_one (ρ : Representation k G V) (K : Subgroup G) :
    weightSpace (ρ.comp K.toSubmonoid.subtype) 1 = weightSpace (ρ.comp K.subtype) 1 := by
  simpa only [MonoidHom.one_comp] using weightSpace_comp_toSubmonoid_subtype ρ 1 K

/-- A vector is fixed by a subgroup `K` if and only if every element of `K` fixes it. -/
theorem mem_weightSpace_comp_subgroup_subtype_one_iff {ρ : Representation k G V}
    {K : Subgroup G} {v : V} :
    v ∈ weightSpace (ρ.comp K.subtype) 1 ↔ ∀ g ∈ K, ρ g v = v := by
  rw [← weightSpace_comp_toSubmonoid_subtype_one, mem_weightSpace_comp_subtype_one_iff]
  simp only [Subgroup.mem_toSubmonoid]

/-- For a group retraction `r ∘ a = id` and subgroups `L₀ ≤ L.comap a` and `L ≤ L₀.comap r`, the
`L`-fixed vectors split as the intersection of the `L₀`-fixed vectors (via `a`) and the
`(r.ker ⊓ L)`-fixed vectors. -/
theorem weightSpace_eq_inf_of_retraction {H : Type*} [Group H] (ρ : Representation k G V)
    {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h) {L : Subgroup G} {L₀ : Subgroup H}
    (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r) :
    weightSpace (ρ.comp L.subtype) 1 =
      weightSpace ((ρ.comp a).comp L₀.subtype) 1 ⊓ weightSpace (ρ.comp (r.ker ⊓ L).subtype) 1 := by
  apply le_antisymm
  · exact le_inf (by
      simpa only [MonoidHom.one_comp, weightSpace_comp_toSubmonoid_subtype_one] using
        weightSpace_le_weightSpace_comp_of_le_comap ρ (L := L.toSubmonoid) (L₀ := L₀.toSubmonoid)
          (fun h hh ↦ hL₀ hh) 1) fun v hv ↦
      mem_weightSpace.mpr fun g ↦ by simpa using mem_weightSpace.mp hv ⟨g, g.property.right⟩
  · rintro v ⟨hv_loc, hv_ker⟩
    refine mem_weightSpace.mpr fun g ↦ ?_
    have hrg : r g ∈ L₀ := hL g.property
    have hker : (g : G) * (a (r g))⁻¹ ∈ r.ker ⊓ L :=
      ⟨by simp [hr], L.mul_mem g.property (L.inv_mem (hL₀ hrg))⟩
    have hfix_loc : ρ (a (r g)) v = v := by simpa using mem_weightSpace.mp hv_loc ⟨r g, hrg⟩
    have hfix_ker : ρ ((g : G) * (a (r g))⁻¹) v = v := by
      simpa using mem_weightSpace.mp hv_ker ⟨(g : G) * (a (r g))⁻¹, hker⟩
    calc (ρ.comp L.subtype) g v = ρ ((g : G) * (a (r g))⁻¹) (ρ (a (r g)) v) := by
          rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul,
            inv_mul_cancel_right]
      _ = (1 : L →* k) g • v := by rw [hfix_loc, hfix_ker]; simp

end Subgroup

section Reduction

variable {k V G Q S : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [Group G] [Group Q] [Monoid S]

variable (ρ : Representation k G V) (red : G →* Q) {H : Subgroup Q} (χ : H →* k)

/-- Membership in the pulled-back weight space means every lift of an element of the
subgroup acts by the character of its reduction. -/
theorem mem_weightSpace_comp_subgroupComap_iff {v : V} :
    v ∈ weightSpace (ρ.comp (H.comap red).subtype) (χ.comp (red.subgroupComap H)) ↔
      ∀ (b : G) (h : H), red b = h → ρ b v = χ h • v := by
  rw [mem_weightSpace]
  constructor
  · intro hv b h hb
    let b' : H.comap red := ⟨b, Subgroup.mem_comap.mpr (hb ▸ h.property)⟩
    have hb' : red.subgroupComap H b' = h := by
      apply Subtype.ext
      exact (MonoidHom.subgroupComap_apply_coe red H b').trans hb
    simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, hb'] using hv b'
  · intro hv b
    simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using
      hv b (red.subgroupComap H b) (MonoidHom.subgroupComap_apply_coe red H b).symm

/-- On the pulled-back weight space, a lift acts by the character of its reduction. -/
theorem apply_eq_smul_of_mem_weightSpace_of_map_eq {v : V}
    (hv : v ∈ weightSpace (ρ.comp (H.comap red).subtype) (χ.comp (red.subgroupComap H)))
    {b : G} {h : H} (hb : red b = h) : ρ b v = χ h • v :=
  (ρ.mem_weightSpace_comp_subgroupComap_iff red χ).mp hv b h hb

/-- Two elements with the same reduction have the same action on the pulled-back weight space. -/
theorem apply_eq_apply_of_mem_weightSpace_of_map_eq {v : V}
    (hv : v ∈ weightSpace (ρ.comp (H.comap red).subtype) (χ.comp (red.subgroupComap H)))
    {g g' : G} (heq : red g = red g') : ρ g v = ρ g' v := by
  have hfix (b : red.ker) : ρ b v = v := by
    simpa only [map_one, one_smul] using
      ρ.apply_eq_smul_of_mem_weightSpace_of_map_eq red χ hv (h := 1)
        (MonoidHom.mem_ker.mp b.property)
  exact ρ.apply_eq_apply_of_quotientGroup_mk_eq hfix
    (QuotientGroup.eq.mpr (by simp [MonoidHom.mem_ker, heq]))

/-- A lift preserves the pulled-back weight space if inverse conjugation by its reduction
preserves the subgroup and its character. -/
theorem apply_mem_weightSpace_comp_subgroupComap {g : G}
    (hg : ∀ h : H, ∃ h' : H, (red g)⁻¹ * h * red g = h' ∧ χ h' = χ h)
    {v : V}
    (hv : v ∈ weightSpace (ρ.comp (H.comap red).subtype) (χ.comp (red.subgroupComap H))) :
    ρ g v ∈ weightSpace (ρ.comp (H.comap red).subtype) (χ.comp (red.subgroupComap H)) := by
  rw [mem_weightSpace]
  intro b
  obtain ⟨h', hconj, hchar⟩ := hg (red.subgroupComap H b)
  have hred : red (g⁻¹ * b * g) = h' := by
    rw [map_mul, map_mul, map_inv]
    exact hconj
  have hfix := ρ.apply_eq_smul_of_mem_weightSpace_of_map_eq red χ hv hred
  calc
    ρ b (ρ g v) = ρ (b * g) v := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ (g * (g⁻¹ * b * g)) v := by simp [← mul_assoc]
    _ = ρ g (ρ (g⁻¹ * b * g) v) := by rw [map_mul, mul_apply_eq_comp]
    _ = χ (red.subgroupComap H b) • ρ g v := by rw [hfix, hchar, map_smul]

variable (φ : S →* Q)
  (hlift : ∀ s, ∃ g, red g = φ s)
  (hχ : ∀ (s : S) (h : H), ∃ h' : H, (φ s)⁻¹ * h * φ s = h' ∧ χ h' = χ h)

private noncomputable def chooseLift (s : S) : G :=
  (hlift s).choose

@[simp]
private theorem map_chooseLift (s : S) : red (chooseLift red φ hlift s) = φ s :=
  (hlift s).choose_spec

/-- A monoid homomorphism acts on the pulled-back weight space by lifts through reduction
when each image element lifts and its inverse conjugation preserves the subgroup and character. -/
noncomputable def weightSpaceLift :
    Representation k S (weightSpace (ρ.comp (H.comap red).subtype)
      (χ.comp (red.subgroupComap H))) where
  toFun s := (ρ (chooseLift red φ hlift s)).restrict fun _ hv ↦
    ρ.apply_mem_weightSpace_comp_subgroupComap red χ
      (by simpa only [map_chooseLift] using hχ s) hv
  map_one' := by
    ext v
    simp only [LinearMap.coe_restrict_apply, one_apply_eq_self]
    calc
      _ = ρ 1 v := ρ.apply_eq_apply_of_mem_weightSpace_of_map_eq red χ v.property (by simp)
      _ = _ := by simp
  map_mul' s t := by
    ext v
    simp only [LinearMap.coe_restrict_apply, mul_apply_eq_comp]
    rw [← mul_apply_eq_comp, ← map_mul]
    exact ρ.apply_eq_apply_of_mem_weightSpace_of_map_eq red χ v.property (by simp)

/-- Evaluate `weightSpaceLift` using any lift of the given element. -/
theorem weightSpaceLift_apply (s : S)
    (v : weightSpace (ρ.comp (H.comap red).subtype) (χ.comp (red.subgroupComap H))) {g : G}
    (hg : red g = φ s) : (ρ.weightSpaceLift red χ φ hlift hχ s v : V) = ρ g v :=
  ρ.apply_eq_apply_of_mem_weightSpace_of_map_eq red χ v.property
    ((map_chooseLift red φ hlift s).trans hg.symm)

end Reduction

section SubgroupReduction

variable {k G Q V S : Type*} [CommSemiring k] [Group G] [Group Q] [Monoid S] [AddCommMonoid V]
  [Module k V] (ρ : Representation k G V) {K₀ : Subgroup G} (red : K₀ →* Q) {H : Subgroup Q}
  (χ : H →* k) {K : Subgroup G} (χK : K →* k) (hK : K = (H.comap red).map K₀.subtype)
  (hχK : ∀ (g : K₀) (hg : (g : G) ∈ K) (hgH : red g ∈ H), χK ⟨g, hg⟩ = χ ⟨red g, hgH⟩)

include hK hχK in
/-- Let `K` be the image in `G` of the inverse image of `H` under a reduction `red : K₀ →* Q` of a
subgroup `K₀`, with a character `χK` that is `χ` of the reduction. Then the `χK`-vectors of `K`
are the `χ ∘ red`-vectors of the inverse image of `H` in `K₀`. -/
theorem weightSpace_comp_subtype_eq_weightSpace_comp_subgroupComap :
    weightSpace (ρ.comp K.subtype) χK =
      weightSpace ((ρ.comp K₀.subtype).comp (H.comap red).subtype)
        (χ.comp (red.subgroupComap H)) := by
  subst hK
  ext v
  simp only [mem_weightSpace, MonoidHom.comp_apply, Subgroup.coe_subtype]
  constructor
  · intro hv g
    have hgH : red g ∈ H := Subgroup.mem_comap.mp g.prop
    have hgK : ((g : K₀) : G) ∈ (H.comap red).map K₀.subtype := Subgroup.mem_map_of_mem _ g.prop
    have e : red.subgroupComap H g = ⟨red g, hgH⟩ :=
      Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)
    rw [e, ← hχK _ hgK hgH]
    exact hv ⟨_, hgK⟩
  · rintro hv ⟨g, hgK⟩
    obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.mp hgK
    have hgH : red g₀ ∈ H := Subgroup.mem_comap.mp hg₀
    have e : red.subgroupComap H ⟨g₀, hg₀⟩ = ⟨red g₀, hgH⟩ :=
      Subtype.ext (MonoidHom.subgroupComap_apply_coe _ _ _)
    have := hv ⟨g₀, hg₀⟩
    rw [e, ← hχK _ hgK hgH] at this
    exact this

variable (φ : S →* Q) (hlift : ∀ s, ∃ g, red g = φ s)
  (hχ : ∀ (s : S) (h : H), ∃ h' : H, (φ s)⁻¹ * h * φ s = h' ∧ χ h' = χ h)

/-- `weightSpaceLift` transported to the `χK`-vectors of `K`, for `K` the image in `G` of the
inverse image of `H` under `red : K₀ →* Q` and `χK` the character `χ` of the reduction. -/
noncomputable def weightSpaceSubgroupLift :
    Representation k S (weightSpace (ρ.comp K.subtype) χK) :=
  (Representation.weightSpaceLift (ρ.comp K₀.subtype) red χ φ hlift hχ).transport
    (LinearEquiv.ofEq _ _
      (ρ.weightSpace_comp_subtype_eq_weightSpace_comp_subgroupComap red χ χK hK hχK).symm)

/-- `weightSpaceSubgroupLift` acts by any lift in `K₀`. -/
theorem weightSpaceSubgroupLift_apply (s : S) (v : weightSpace (ρ.comp K.subtype) χK) {g : K₀}
    (hg : red g = φ s) :
    (ρ.weightSpaceSubgroupLift red χ χK hK hχK φ hlift hχ s v : V) = ρ g v := by
  simp only [weightSpaceSubgroupLift, transport_apply, LinearEquiv.coe_ofEq_apply]
  rw [weightSpaceLift_apply _ _ _ _ _ _ _ _ hg]
  simp

end SubgroupReduction

section Quotient

variable {k G Q V : Type*} [CommSemiring k] [Group G] [Group Q] [AddCommMonoid V] [Module k V]

/-- `red.ker.map H.subtype` is the image in `G` of the inverse image of `⊥` under `red`. -/
private theorem ker_map_subtype_eq_map_comap_bot {H : Subgroup G} (red : H →* Q) :
    red.ker.map H.subtype = ((⊥ : Subgroup Q).comap red).map H.subtype := by
  rw [MonoidHom.comap_bot]

/-- The invariants of `red.ker.map H.subtype` under `ρ` coincide with the pulled-back weight space
of `ρ.comp H.subtype` along `red` for the trivial subgroup and trivial character. -/
theorem weightSpace_comp_ker_map_subtype_one (ρ : Representation k G V) {H : Subgroup G}
    (red : H →* Q) :
    weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1 =
      weightSpace ((ρ.comp H.subtype).comp ((⊥ : Subgroup Q).comap red).subtype)
        ((1 : (⊥ : Subgroup Q) →* k).comp (red.subgroupComap ⊥)) :=
  ρ.weightSpace_comp_subtype_eq_weightSpace_comp_subgroupComap red 1 1
    (ker_map_subtype_eq_map_comap_bot red) fun _ _ _ ↦ by simp

private theorem conj_mem_bot_one {k Q : Type*} [CommSemiring k] [Group Q]
    (q : Q) (x : (⊥ : Subgroup Q)) :
    ∃ x' : (⊥ : Subgroup Q), q⁻¹ * x * q = x' ∧
      (1 : (⊥ : Subgroup Q) →* k) x' = (1 : (⊥ : Subgroup Q) →* k) x :=
  ⟨1, by simp [Subgroup.mem_bot.mp x.property], rfl⟩

/-- Elements of `H` preserve the invariants of `red.ker.map H.subtype`. -/
theorem apply_mem_weightSpace_comp_ker_map_subtype_one (ρ : Representation k G V) {H : Subgroup G}
    (red : H →* Q) (h : H) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :
    ρ h v ∈ weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1 := by
  rw [ρ.weightSpace_comp_ker_map_subtype_one red] at hv ⊢
  exact apply_mem_weightSpace_comp_subgroupComap (ρ.comp H.subtype) red (1 : (⊥ : Subgroup Q) →* k)
    (g := h) (conj_mem_bot_one (red h)) hv

/-- The quotient representation of `Q` on the invariants of `red.ker.map H.subtype`, induced by a
surjective homomorphism `red : H →* Q` from a subgroup `H ≤ G`: the case `⊥` with trivial
characters of `Representation.weightSpaceSubgroupLift`. -/
noncomputable def quotientToKerInvariants (ρ : Representation k G V) {H : Subgroup G}
    (red : H →* Q) (hred : Function.Surjective red) :
    Representation k Q (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :=
  ρ.weightSpaceSubgroupLift red (1 : (⊥ : Subgroup Q) →* k) 1
    (ker_map_subtype_eq_map_comap_bot red) (fun _ _ _ ↦ by simp) (MonoidHom.id Q) hred
    conj_mem_bot_one

/-- Evaluating `ρ.quotientToKerInvariants red hred` at `q : Q` agrees with applying `ρ` to any lift
`h : H` of `q`. -/
theorem quotientToKerInvariants_apply (ρ : Representation k G V) {H : Subgroup G}
    (red : H →* Q) (hred : Function.Surjective red) (q : Q)
    (v : weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) {h : H} (hh : red h = q) :
    (ρ.quotientToKerInvariants red hred q v : V) = ρ h v := by
  rw [quotientToKerInvariants]
  exact ρ.weightSpaceSubgroupLift_apply red _ _ _ _ (MonoidHom.id Q) hred conj_mem_bot_one q v
    (by rw [hh, MonoidHom.id_apply])

/-- Evaluating `ρ.quotientToKerInvariants red hred` at `red h` agrees with `ρ h`. -/
@[simp]
theorem quotientToKerInvariants_apply_red (ρ : Representation k G V) {H : Subgroup G}
    (red : H →* Q) (hred : Function.Surjective red) (h : H)
    (v : weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :
    (ρ.quotientToKerInvariants red hred (red h) v : V) = ρ h v :=
  ρ.quotientToKerInvariants_apply red hred (red h) v rfl

/-- The fixed vectors of the kernel of `red : H →* Q` that lie in a subrepresentation `W` of `ρ`,
as a subrepresentation of `ρ.quotientToKerInvariants red hred`. -/
noncomputable def kerInvariantsInf (ρ : Representation k G V) {H : Subgroup G} (red : H →* Q)
    (hred : Function.Surjective red) (W : Subrepresentation ρ) :
    Subrepresentation (ρ.quotientToKerInvariants red hred) where
  toSubmodule := W.toSubmodule.submoduleOf (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1)
  apply_mem_toSubmodule q x hx := by
    obtain ⟨h, rfl⟩ := hred q
    rw [Submodule.mem_submoduleOf, quotientToKerInvariants_apply_red]
    exact W.apply_mem_toSubmodule _ (Submodule.mem_submoduleOf.1 hx)

/-- The underlying submodule of `ρ.kerInvariantsInf red hred W`: the kernel-fixed vectors in `W`,
inside all kernel-fixed vectors. -/
@[simp]
theorem kerInvariantsInf_toSubmodule (ρ : Representation k G V) {H : Subgroup G} (red : H →* Q)
    (hred : Function.Surjective red) (W : Subrepresentation ρ) :
    (ρ.kerInvariantsInf red hred W).toSubmodule =
      W.toSubmodule.submoduleOf (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :=
  (rfl)

/-- A kernel-fixed vector lies in `ρ.kerInvariantsInf red hred W` exactly when it lies in `W`. -/
@[simp]
theorem mem_kerInvariantsInf_iff {ρ : Representation k G V} {H : Subgroup G} {red : H →* Q}
    {hred : Function.Surjective red} {W : Subrepresentation ρ}
    {x : weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1} :
    x ∈ ρ.kerInvariantsInf red hred W ↔ (x : V) ∈ W :=
  Submodule.mem_submoduleOf

end Quotient

end Representation
