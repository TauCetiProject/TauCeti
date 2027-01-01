/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Pi.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Data.Set.Pointwise.Support
public import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.RepresentationTheory.Quotient

/-!
# Stabilizers of vectors and subsets in a representation

Mathlib's `Mathlib.RepresentationTheory.Stabilizer` introduces `Representation.stabilizer ρ v` and
records how it behaves under zero, scalar multiplication, addition, finite sums, intertwining maps,
and conjugation by group elements. This file supplies structural identities needed to compute vector
and subset stabilizers across standard constructions on representations:

* subrepresentations (`Subrepresentation.stabilizer_toRepresentation`), injective intertwining maps
  (`Representation.IntertwiningMap.stabilizer_apply_of_injective`), equivalences
  (`Representation.Equiv.stabilizer_apply`), and quotients
  (`Subrepresentation.le_stabilizer_quotient_mk`);
* restriction along a group homomorphism (`Representation.stabilizer_comp` and
  `Representation.map_stabilizer_comp_of_surjective`), vectors fixed by all of `G`
  (`Representation.stabilizer_eq_top_of_forall`), trivial and subsingleton representations,
  binary and arbitrary products (`Representation.stabilizer_prod`, `Representation.stabilizer_pi`,
  `Representation.stabilizer_pi_ofMulAction_quotient_basepoint`), and kernels of tensor
  products and Hom representations (`Representation.ker_inf_ker_le_ker_tprod`,
  `Representation.ker_inf_ker_le_ker_linHom`);
* permutation and left regular representations (`Representation.stabilizer_ofMulAction_single`,
  `Representation.finite_stabilizer_leftRegular`) and trivial subgroup restrictions
  (`Representation.isTrivial_comp_subtype_iff` and
  `Representation.le_stabilizer_of_isTrivial_comp_subtype`);
* the Galois-style correspondence `v ∈ invariants (ρ.comp H.subtype) ↔ H ≤ ρ.stabilizer v`
  linking stabilizers to subgroup invariants (`Representation.mem_invariants_comp_subtype_iff`).

For a vector `v : V`, the **orbit map** `G ⧸ stabilizer ρ v → V`, `[g] ↦ ρ g v`
(`Representation.orbitMap`), is well defined because `ρ g v` depends only on the coset
`g (stabilizer ρ v)`. It is equivariant for the action of `G` on the cosets by left multiplication
(`Representation.orbitMap_smul`), injective (`Representation.orbitMap_injective`), and its range is
the orbit `{ρ g v | g ∈ G}` of `v` (`Representation.range_orbitMap`), which is also the orbit of
each of its points (`Representation.range_orbitMap_eq_of_mem_range`). For a vector fixed by
every element of `G`, as in a trivial representation, it is constant
(`Representation.orbitMap_eq_self_of_forall`, `Representation.orbitMap_eq_self`) on a single coset
(`Representation.subsingleton_quotient_stabilizer_of_forall`,
`Representation.subsingleton_quotient_stabilizer`), and the orbit is the point `v`
(`Representation.range_orbitMap_eq_singleton_of_forall`,
`Representation.range_orbitMap_eq_singleton`). The coadjoint orbit `G ⧸ G_ν` of a Lie group,
with the orbit map of the coadjoint representation, is the main instance.

Let a group `G` act linearly on an `R`-module `M` through `ρ`. Every element fixing a set `s`
pointwise fixes `Submodule.span R s` (`Representation.biInf_stabilizer_span`), and pulling `ρ` back
along a group homomorphism pulls back point stabilizers (`Representation.stabilizer_comp`) and
pushes them forward when surjective (`Representation.map_stabilizer_comp_of_surjective`).

When `G` is finite and acts on a vector space `V` over an infinite field `K` (without dimension or
characteristic restrictions), the pointwise stabilizer `⨅ w ∈ U, ρ.stabilizer w` of any subspace `U`
equals `ρ.stabilizer v` for a single general-position vector `v ∈ U`, via subspace avoidance
(`Submodule.exists_forall_notMem_of_forall_ne_top`).

## Main definitions

* `Representation.orbitMap`: the orbit map `G ⧸ ρ.stabilizer v → V`.
* `Subrepresentation.invariantsToRepresentationCompToInvariants`: the inclusion of the invariants
  of a subrepresentation into the invariants of the ambient representation.

## Main results

* `Subrepresentation.stabilizer_toRepresentation`
* `Subrepresentation.mem_invariants_toRepresentation_comp_iff`: a vector of a subrepresentation is
  invariant exactly when it is invariant in the ambient representation.
* `Representation.IntertwiningMap.stabilizer_apply_of_injective`
* `Representation.Equiv.stabilizer_apply`
* `Representation.IntertwiningMap.bijOn_invariants`: an injective intertwining map whose image
  contains the invariants of a subgroup restricts to a bijection between these invariants.
* `Representation.stabilizer_eq_top_iff_mem_invariants`: the vectors with stabilizer `⊤` are the
  invariants.
* `Representation.stabilizer_ofDistribMulAction`,
  `Representation.mem_invariants_ofDistribMulAction_iff`,
  `Representation.stabilizer_eq_top_iff_mem_invariants_ofDistribMulAction`: for the representation
  of a distributive action, stabilizers are those of the action, and the invariants are the
  vectors fixed by every element, equivalently with full stabilizer.
* `Representation.stabilizer_prod`, `Representation.stabilizer_pi`, and
  `Representation.stabilizer_pi_ofMulAction_quotient_basepoint`
* `Representation.stabilizer_directSum`, `Representation.stabilizer_directSum_eq_iInf_support`:
  stabilizers in direct sums, where only the finitely many nonzero components of a vector
  constrain its stabilizer.
* `Subrepresentation.le_stabilizer_quotient_mk`
* `Representation.stabilizer_ofMulAction_single` and `Representation.finite_stabilizer_leftRegular`
* `Representation.isTrivial_comp_subtype_iff` and
  `Representation.le_stabilizer_of_isTrivial_comp_subtype`
* `Representation.mem_invariants_comp_subtype_iff`,
  `Representation.invariants_comp_subtype_antitone`, `Representation.map_invariants_comp_subtype`:
  invariants of subgroups, their monotonicity, and their transport under conjugation.
* `Representation.invariantsConjLinearEquiv` restricts the action of `g` to an equivalence
  from the `U`-invariants to the `gUg⁻¹`-invariants. The forward and inverse actions on
  vectors are `ρ g` and `ρ g⁻¹`, as given by `Representation.invariantsConjLinearEquiv_apply`
  and `Representation.invariantsConjLinearEquiv_symm_apply`.
* `Representation.invariantsTrivialEquiv`: the invariants of a trivial representation, restricted
  to any subgroup, are the whole module.
* `Representation.le_stabilizer_ofMulAction`
* `Representation.mem_stabilizer_dual_iff`, `Representation.le_stabilizer_dual`
* `Representation.apply_out_mk_of_le_stabilizer`: for a subgroup `H` fixing `v`, the vector `ρ g v`
  is the value at the chosen representative of `g H`.
* `Representation.orbitMap_smul`, `Representation.orbitMap_injective`,
  `Representation.range_orbitMap`, `Representation.range_orbitMap_eq_of_mem_range`,
  `Representation.range_orbitMap_eq_singleton_of_forall`,
  `Representation.finsum_mem_range_eq_finsum_out` and
  `Representation.natCard_range_eq_index_stabilizer`: the orbit is in bijection with the cosets of
  the stabilizer.
* `Representation.biInf_stabilizer_span`: pointwise stabilizer of `Submodule.span R s`.
* `Representation.apply_inclusion_apply_of_mem_normalizer`: an element normalising a subgroup
  preserves the vectors fixed by that subgroup.
* `Representation.stabilizer_comp`, `Representation.map_stabilizer_comp_of_surjective`,
  `Representation.comap_mk'_stabilizer_ofQuotient`, and `Representation.map_mk'_stabilizer`:
  pullback and pushforward of point stabilizers under group homomorphisms and quotients.
* `Representation.exists_mem_stabilizer_eq_biInf` and
  `Representation.exists_mem_span_stabilizer_eq_biInf`: general-position stabilizer witnesses in `U`
  and `Submodule.span K s` over an infinite field.

## References

* R. Kane, *Reflection Groups and Invariant Theory*, CMS Books in Mathematics, Springer (2001),
  § 22.1.
-/

public section

open scoped MonoidAlgebra Pointwise

namespace Subrepresentation

/-- The stabilizer of a vector of a subrepresentation is its stabilizer in the ambient
representation. -/
@[simp]
theorem stabilizer_toRepresentation {A G V : Type*} [Semiring A] [Group G]
    [AddCommMonoid V] [Module A V] {ρ : Representation A G V} (ρ' : Subrepresentation ρ)
    (v : ρ'.toSubmodule) : ρ'.toRepresentation.stabilizer v = ρ.stabilizer v := by
  ext g
  rw [Representation.mem_stabilizer, Representation.mem_stabilizer,
    Subrepresentation.toRepresentation_apply_coe]

/-- A vector of a subrepresentation is invariant under `S.toRepresentation.comp φ` exactly when it
is invariant under `ρ.comp φ` in the ambient representation. -/
theorem mem_invariants_toRepresentation_comp_iff {A G H V : Type*} [CommRing A] [Group G]
    [Group H] [AddCommGroup V] [Module A V] {ρ : Representation A G V}
    {S : Subrepresentation ρ} {φ : H →* G} {v : S.toSubmodule} :
    v ∈ Representation.invariants (S.toRepresentation.comp φ) ↔
      (v : V) ∈ Representation.invariants (ρ.comp φ) := by
  rw [Representation.mem_invariants, Representation.mem_invariants]
  exact forall_congr' fun _ ↦ Subtype.ext_iff

/-- The inclusion of the vectors of a subrepresentation invariant under
`S.toRepresentation.comp φ` into the vectors invariant under `ρ.comp φ`. -/
def invariantsToRepresentationCompToInvariants {A G H V : Type*} [CommRing A] [Group G]
    [Group H] [AddCommGroup V] [Module A V] {ρ : Representation A G V}
    (S : Subrepresentation ρ) (φ : H →* G) :
    Representation.invariants (S.toRepresentation.comp φ) →ₗ[A]
      Representation.invariants (ρ.comp φ) where
  toFun v := ⟨v.val.val, mem_invariants_toRepresentation_comp_iff.1 v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `invariantsToRepresentationCompToInvariants` does not change the underlying vector. -/
@[simp]
theorem coe_invariantsToRepresentationCompToInvariants_apply {A G H V : Type*} [CommRing A]
    [Group G] [Group H] [AddCommGroup V] [Module A V] {ρ : Representation A G V}
    (S : Subrepresentation ρ) (φ : H →* G)
    (v : Representation.invariants (S.toRepresentation.comp φ)) :
    (S.invariantsToRepresentationCompToInvariants φ v : V) = v.val.val :=
  (rfl)

/-- Taking the quotient by a subrepresentation can only enlarge the stabilizer of a vector. -/
theorem le_stabilizer_quotient_mk {A G V : Type*} [Ring A] [Group G]
    [AddCommGroup V] [Module A V] {ρ : Representation A G V} (S : Subrepresentation ρ) (v : V) :
    ρ.stabilizer v ≤ S.quotient.stabilizer (Submodule.Quotient.mk v) :=
  Representation.IntertwiningMap.stabilizer_le
    (Rep.mkQ (Rep.of ρ) S.toSubmodule fun g _ hw ↦ S.apply_mem_toSubmodule g hw).hom v

end Subrepresentation

namespace Representation

section Semiring

variable {A G V W : Type*} [Semiring A] [Group G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

/-- The carrier of `ρ.stabilizer v` is `{g : G | ρ g v = v}`. -/
theorem coe_stabilizer (ρ : Representation A G V) (v : V) :
    ((ρ.stabilizer v : Subgroup G) : Set G) = {g : G | ρ g v = v} :=
  (rfl)

/-- The stabilizers of an injective intertwining map agree with those of its source. -/
theorem IntertwiningMap.stabilizer_apply_of_injective (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) (v : V) : σ.stabilizer (f v) = ρ.stabilizer v := by
  ext g
  rw [mem_stabilizer, mem_stabilizer, ← f.isIntertwining, hf.eq_iff]

/-- An equivalence of representations preserves the stabilizer of every vector. -/
@[simp]
theorem Equiv.stabilizer_apply (e : Equiv ρ σ) (v : V) : σ.stabilizer (e v) = ρ.stabilizer v :=
  e.toIntertwiningMap.stabilizer_apply_of_injective (EquivLike.injective e) v

/-- A vector fixed by every element of `G` has stabilizer `⊤`. -/
theorem stabilizer_eq_top_of_forall {v : V} (hv : ∀ g, ρ g v = v) : ρ.stabilizer v = ⊤ :=
  eq_top_iff.2 fun g _ ↦ mem_stabilizer.2 (hv g)

/-- The stabilizer of a vector under `Representation.ofDistribMulAction A G V` is its stabilizer
for the action of `G` on `V`. -/
@[simp]
theorem stabilizer_ofDistribMulAction [DistribMulAction G V] [SMulCommClass G A V] (v : V) :
    (ofDistribMulAction A G V).stabilizer v = MulAction.stabilizer G v :=
  rfl

/-- Adding a vector fixed by every element of `G` does not change the stabilizer. -/
theorem stabilizer_add_of_forall [IsRightCancelAdd V] {ν : V} (hν : ∀ g, ρ g ν = ν) (v : V) :
    ρ.stabilizer (v + ν) = ρ.stabilizer v := by
  ext g
  rw [mem_stabilizer, mem_stabilizer, map_add, hν, add_left_inj]

/-- Every vector in a trivial representation has stabilizer `⊤`. -/
@[simp]
theorem stabilizer_eq_top (ρ : Representation A G V) [ρ.IsTrivial] (v : V) :
    ρ.stabilizer v = ⊤ :=
  stabilizer_eq_top_of_forall fun g ↦ isTrivial_apply ρ g v

/-- Every group element stabilizes every vector of a trivial representation. -/
theorem mem_stabilizer_of_isTrivial (ρ : Representation A G V) [ρ.IsTrivial] (g : G) (v : V) :
    g ∈ ρ.stabilizer v :=
  mem_stabilizer.2 (isTrivial_apply ρ g v)

/-- Every vector in a representation on a subsingleton module has stabilizer `⊤`. -/
@[simp]
theorem stabilizer_eq_top_of_subsingleton (ρ : Representation A G V) [Subsingleton V] (v : V) :
    ρ.stabilizer v = ⊤ := by
  ext g
  simp [Subsingleton.elim (ρ g v) v]

/-- The stabilizer of a pair in a binary product representation is the intersection of the
component stabilizers. -/
@[simp]
theorem stabilizer_prod (ρ : Representation A G V) (σ : Representation A G W) (x : V × W) :
    (ρ.prod σ).stabilizer x = ρ.stabilizer x.fst ⊓ σ.stabilizer x.snd := by
  ext g
  simp [Prod.ext_iff]

/-- The stabilizer of a family in a product representation `Representation.pi ρ` is the infimum of
the component stabilizers. -/
@[simp]
theorem stabilizer_pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (ρ : ∀ i, Representation A G (M i)) (x : ∀ i, M i) :
    (Representation.pi ρ).stabilizer x = ⨅ i, (ρ i).stabilizer (x i) := by
  ext g
  simp [Subgroup.mem_iInf, funext_iff]

/-- The stabilizer of a vector of a direct sum of a family is the intersection of the stabilizers
of its components. -/
@[simp]
theorem stabilizer_directSum {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module A (V i)] (ρ : ∀ i, Representation A G (V i))
    (x : DirectSum ι V) :
    (directSum ρ).stabilizer x = ⨅ i, (ρ i).stabilizer (x i) := by
  ext g
  simp [mem_stabilizer, DirectSum.ext_iff]

/-- The stabilizer of a vector of a direct sum of a family is the intersection of the stabilizers
of its finitely many nonzero components. -/
theorem stabilizer_directSum_eq_iInf_support {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module A (V i)] [∀ i (v : V i), Decidable (v ≠ 0)]
    (ρ : ∀ i, Representation A G (V i)) (x : DirectSum ι V) :
    (directSum ρ).stabilizer x = ⨅ i ∈ x.support, (ρ i).stabilizer (x i) := by
  rw [stabilizer_directSum]
  refine le_antisymm (le_iInf₂ fun i _ ↦ iInf_le _ i) (le_iInf fun i ↦ ?_)
  by_cases hi : i ∈ x.support
  · exact iInf₂_le i hi
  · rw [DFinsupp.notMem_support_iff.1 hi]
    exact fun g _ ↦ mem_stabilizer.2 (map_zero _)

section MulAction

variable {X : Type*} [MulAction G X]

/-- In a permutation representation `A[X]`, the point stabilizer of `x` fixes every scalar
multiple `single x a` of the basis vector at `x`. -/
theorem le_stabilizer_ofMulAction_single (x : X) (a : A) :
    MulAction.stabilizer G x ≤ (ofMulAction A G X).stabilizer (MonoidAlgebra.single x a) := by
  intro g hg
  rw [mem_stabilizer]
  simp [MulAction.mem_stabilizer_iff.mp hg]

/-- The stabilizer of a basis vector of a permutation representation is the stabilizer of the
point, for nonzero coefficient. -/
@[simp]
theorem stabilizer_ofMulAction_single (x : X) {r : A} (hr : r ≠ 0) :
    (ofMulAction A G X).stabilizer (MonoidAlgebra.single x r) = MulAction.stabilizer G x := by
  ext g
  rw [mem_stabilizer, ofMulAction_single, MonoidAlgebra.single_left_inj hr,
    MulAction.mem_stabilizer_iff]

/-- The stabilizer of the family of basepoint cosets `fun i ↦ single ↑1 1` in the product
`∏ i, A[G ⧸ H i]` of coset permutation representations over a nontrivial semiring is `⨅ i, H i`. -/
theorem stabilizer_pi_ofMulAction_quotient_basepoint [Nontrivial A] {ι : Type*}
    (H : ι → Subgroup G) :
    (Representation.pi fun i ↦ ofMulAction A G (G ⧸ H i)).stabilizer
        (fun i ↦ MonoidAlgebra.single ((1 : G) : G ⧸ H i) (1 : A)) =
      ⨅ i, H i := by
  simp only [stabilizer_pi, stabilizer_ofMulAction_single _ one_ne_zero,
    MulAction.stabilizer_quotient]

/-- A subgroup fixing every point of `X` fixes every vector of the permutation representation on
`A[X]`. -/
theorem le_stabilizer_ofMulAction {U : Subgroup G}
    (h : ∀ x : X, U ≤ MulAction.stabilizer G x) (v : MonoidAlgebra A X) :
    U ≤ (ofMulAction A G X).stabilizer v := by
  intro g hg
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact mem_stabilizer.2 (map_zero _)
  | add f₁ f₂ h₁ h₂ =>
    exact mem_stabilizer.2 (by rw [map_add, mem_stabilizer.1 h₁, mem_stabilizer.1 h₂])
  | single x r =>
    exact mem_stabilizer.2 (by rw [ofMulAction_single, MulAction.mem_stabilizer_iff.1 (h x hg)])

end MulAction

/-- **Every nonzero vector in the left regular representation has finite stabilizer.** -/
theorem finite_stabilizer_leftRegular {x : A[G]} (hx : x ≠ 0) :
    ((leftRegular A G).stabilizer x : Set G).Finite := by
  have hs₀ : (Function.support x.coeff).Nonempty := by
    simpa using Finsupp.support_nonempty_iff.mpr (MonoidAlgebra.coeff_eq_zero.not.mpr hx)
  refine (MulAction.stabilizer_finite (G := G) hs₀
    (x.coeff.support.finite_toSet.subset fun _ ↦ Finsupp.mem_support_iff.mpr)).subset
    fun g hg ↦ ?_
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← support_comp_inv_smul]
  congr 1
  ext y
  simpa [coeff_ofMulAction] using congrArg (fun z : A[G] ↦ z.coeff y) (mem_stabilizer.mp hg)

/-- The restriction of `ρ` to a subgroup `H` is trivial if and only if `H` fixes every vector of
`V`. -/
theorem isTrivial_comp_subtype_iff (ρ : Representation A G V) (H : Subgroup G) :
    IsTrivial (ρ.comp H.subtype) ↔ ∀ v : V, H ≤ ρ.stabilizer v :=
  ⟨fun h v g hg ↦ LinearMap.congr_fun (h.out ⟨g, hg⟩) v,
    fun h ↦ ⟨fun ⟨_, hg⟩ ↦ LinearMap.ext fun v ↦ h v hg⟩⟩

/-- If the restriction of `ρ` to a subgroup `H` is trivial, then `H` is contained in the
stabilizer of every vector. -/
theorem le_stabilizer_of_isTrivial_comp_subtype (ρ : Representation A G V) (H : Subgroup G)
    [IsTrivial (ρ.comp H.subtype)] (v : V) :
    H ≤ ρ.stabilizer v :=
  (ρ.isTrivial_comp_subtype_iff H).mp ‹_› v

end Semiring

section CommSemiring

variable {A G V : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  {ρ : Representation A G V}

/-- An element of the group fixes a linear form in the dual representation if and only if the linear
form is invariant under that element. -/
theorem mem_stabilizer_dual_iff {f : Module.Dual A V} {g : G} :
    g ∈ ρ.dual.stabilizer f ↔ ∀ v, f (ρ g v) = f v := by
  rw [← inv_mem_iff, mem_stabilizer, LinearMap.ext_iff]
  simp only [dual_apply, inv_inv, Module.Dual.transpose_apply, LinearMap.comp_apply]

/-- A subgroup fixing every vector fixes every linear form in the dual representation. -/
theorem le_stabilizer_dual {U : Subgroup G} (h : ∀ v, U ≤ ρ.stabilizer v)
    (f : Module.Dual A V) : U ≤ ρ.dual.stabilizer f := fun g hg ↦
  mem_stabilizer.2 <| LinearMap.ext fun v ↦ by
    simp only [dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      mem_stabilizer.1 (h v (inv_mem hg))]

/-- An element acting trivially on both factors acts trivially on their tensor product. -/
theorem ker_inf_ker_le_ker_tprod {W : Type*} [AddCommMonoid W] [Module A W]
    (ρ : Representation A G V) (σ : Representation A G W) : ρ.ker ⊓ σ.ker ≤ (ρ.tprod σ).ker :=
  fun g hg ↦ by simp [MonoidHom.mem_ker.mp hg.1, MonoidHom.mem_ker.mp hg.2]

/-- An element acting trivially on both modules acts trivially on their Hom representation. -/
theorem ker_inf_ker_le_ker_linHom {W : Type*} [AddCommMonoid W] [Module A W]
    (ρ : Representation A G V) (σ : Representation A G W) : ρ.ker ⊓ σ.ker ≤ (ρ.linHom σ).ker :=
  fun g hg ↦ by
    ext f x
    simp [linHom_apply, MonoidHom.mem_ker.mp hg.2, MonoidHom.mem_ker.mp (ρ.ker.inv_mem hg.1)]

end CommSemiring

section CommRing

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- A vector is invariant under the restriction of `ρ` to a subgroup `H` exactly when `H` lies in
its stabilizer. -/
theorem mem_invariants_comp_subtype_iff {H : Subgroup G} {v : V} :
    v ∈ invariants (ρ.comp H.subtype) ↔ H ≤ ρ.stabilizer v := by
  simp [mem_invariants, IsMemLE.le_iff_mem_imp_mem]

/-- A vector has stabilizer `⊤` exactly when it is invariant. -/
theorem stabilizer_eq_top_iff_mem_invariants {v : V} :
    ρ.stabilizer v = ⊤ ↔ v ∈ ρ.invariants := by
  rw [eq_top_iff, mem_invariants]
  exact ⟨fun h g ↦ mem_stabilizer.1 (h (Subgroup.mem_top g)), fun h g _ ↦ mem_stabilizer.2 (h g)⟩

/-- An injective `G`-map whose image contains the `K`-invariants restricts to a bijection between
the `K`-invariants. -/
theorem IntertwiningMap.bijOn_invariants {W : Type*} [AddCommGroup W] [Module A W]
    {τ : Representation A G W} {Φ : IntertwiningMap ρ τ}
    (hΦ : Function.Injective Φ) {K : Subgroup G}
    (h : ∀ w ∈ invariants (τ.comp K.subtype), ∃ v, Φ v = w) :
    Set.BijOn Φ (invariants (ρ.comp K.subtype)) (invariants (τ.comp K.subtype)) := by
  have hK (v : V) : Φ v ∈ invariants (τ.comp K.subtype) ↔ v ∈ invariants (ρ.comp K.subtype) := by
    rw [mem_invariants_comp_subtype_iff, mem_invariants_comp_subtype_iff,
      Φ.stabilizer_apply_of_injective hΦ]
  refine ⟨fun v hv ↦ (hK v).2 hv, hΦ.injOn, fun w hw ↦ ?_⟩
  obtain ⟨v, rfl⟩ := h w hw
  exact ⟨v, (hK v).1 hw, rfl⟩

/-- A vector is invariant under `Representation.ofDistribMulAction A G V` exactly when every
element of `G` fixes it. -/
theorem mem_invariants_ofDistribMulAction_iff [DistribMulAction G V] [SMulCommClass G A V]
    {v : V} : v ∈ (ofDistribMulAction A G V).invariants ↔ ∀ g : G, g • v = v :=
  Iff.rfl

/-- A vector is invariant under `Representation.ofDistribMulAction A G V` exactly when its
stabilizer for the action of `G` on `V` is all of `G`. -/
theorem stabilizer_eq_top_iff_mem_invariants_ofDistribMulAction [DistribMulAction G V]
    [SMulCommClass G A V] {v : V} :
    MulAction.stabilizer G v = ⊤ ↔ v ∈ (ofDistribMulAction A G V).invariants := by
  rw [← stabilizer_ofDistribMulAction (A := A)]
  exact stabilizer_eq_top_iff_mem_invariants

/-- The invariants of the restriction to a subgroup shrink as the subgroup grows. -/
theorem invariants_comp_subtype_antitone :
    Antitone fun H : Subgroup G ↦ invariants (ρ.comp H.subtype) := fun _ _ hHK _ hv ↦
  mem_invariants_comp_subtype_iff.2 (hHK.trans (mem_invariants_comp_subtype_iff.1 hv))

/-- `ρ g` maps the invariants of a subgroup `H` onto the invariants of its conjugate `g H g⁻¹`. -/
theorem map_invariants_comp_subtype (g : G) (H : Subgroup G) :
    (invariants (ρ.comp H.subtype)).map (ρ g) =
      invariants (ρ.comp (H.map (MulAut.conj g)).subtype) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_invariants_comp_subtype_iff] at hv
    rw [mem_invariants_comp_subtype_iff, stabilizer_conj]
    exact Subgroup.map_mono hv
  · intro hw
    refine ⟨ρ g⁻¹ w, ?_, self_inv_apply ρ g w⟩
    rw [mem_invariants_comp_subtype_iff] at hw
    rw [SetLike.mem_coe, mem_invariants_comp_subtype_iff, stabilizer_conj]
    intro h hh
    exact Subgroup.mem_map.2 ⟨g * h * g⁻¹, hw (Subgroup.mem_map.2 ⟨h, hh, rfl⟩), by
      simp [mul_assoc]⟩

/-- The action of `g` on a representation `ρ` identifies the `U`-invariants with the
`gUg⁻¹`-invariants, with inverse induced by the action of `g⁻¹`. -/
noncomputable def invariantsConjLinearEquiv (ρ : Representation A G V) (U : Subgroup G)
    (g : G) :
    invariants (ρ.comp U.subtype) ≃ₗ[A] invariants (ρ.comp (U.map (MulAut.conj g)).subtype) :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g)).ofSubmodules _ _
    (ρ.map_invariants_comp_subtype g U)

/-- On underlying vectors, `invariantsConjLinearEquiv` acts by `ρ g`. -/
@[simp]
theorem invariantsConjLinearEquiv_apply (ρ : Representation A G V) {U : Subgroup G}
    (g : G) (x : invariants (ρ.comp U.subtype)) :
    (ρ.invariantsConjLinearEquiv U g x : V) = ρ g x := by
  exact LinearEquiv.ofSubmodules_apply _ (ρ.map_invariants_comp_subtype g U) x

/-- On underlying vectors, the inverse of `invariantsConjLinearEquiv` acts by `ρ g⁻¹`. -/
@[simp]
theorem invariantsConjLinearEquiv_symm_apply (ρ : Representation A G V) {U : Subgroup G}
    (g : G) (y : invariants (ρ.comp (U.map (MulAut.conj g)).subtype)) :
    ((ρ.invariantsConjLinearEquiv U g).symm y : V) = ρ g⁻¹ y := by
  symm
  apply ρ.inv_apply_eq_iff.mpr
  rw [← invariantsConjLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The invariants of a trivial representation, restricted to any subgroup, are the whole
module. -/
noncomputable def invariantsTrivialEquiv (K : Subgroup G) :
    invariants ((trivial A G V).comp K.subtype) ≃ₗ[A] V :=
  LinearEquiv.ofTop _ (eq_top_iff.2 fun v _ _ ↦ by simp)

@[simp]
theorem invariantsTrivialEquiv_apply (K : Subgroup G)
    (v : invariants ((trivial A G V).comp K.subtype)) : invariantsTrivialEquiv K v = v :=
  (rfl)

@[simp]
theorem coe_invariantsTrivialEquiv_symm_apply (K : Subgroup G) (v : V) :
    ((invariantsTrivialEquiv (A := A) K).symm v : V) = v := by
  rw [← invariantsTrivialEquiv_apply, LinearEquiv.apply_symm_apply]

end CommRing

section OrbitMap

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V) (v : V)

/-- The **orbit map** `[g] ↦ ρ g v` from the cosets of the stabilizer of `v` to `V`. It is a
bijection onto the orbit of `v` (`Representation.orbitMap_injective`,
`Representation.range_orbitMap`). -/
def orbitMap : G ⧸ ρ.stabilizer v → V :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun g : G ↦ ρ g v) fun g h hgh ↦ by
    have hk : ρ (g⁻¹ * h) v = v := mem_stabilizer.1 (QuotientGroup.leftRel_apply.1 hgh)
    rw [← mul_inv_cancel_left g h, map_mul, mul_apply_eq_comp, hk]

/-- The orbit map sends the coset of `g` to `ρ g v`. -/
@[simp]
theorem orbitMap_mk (g : G) : ρ.orbitMap v (g : G ⧸ ρ.stabilizer v) = ρ g v :=
  (rfl)

/-- The orbit map is equivariant for the action of `G` on the cosets of the stabilizer by left
multiplication. -/
@[simp]
theorem orbitMap_smul (h : G) (x : G ⧸ ρ.stabilizer v) :
    ρ.orbitMap v (h • x) = ρ h (ρ.orbitMap v x) := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [MulAction.Quotient.smul_coe, smul_eq_mul, orbitMap_mk, orbitMap_mk, map_mul,
    mul_apply_eq_comp]

/-- The orbit map is injective: `ρ g v = ρ h v` exactly when `g⁻¹ h` stabilizes `v`. -/
theorem orbitMap_injective : Function.Injective (ρ.orbitMap v) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with | H g =>
  induction y using QuotientGroup.induction_on with | H h =>
  refine QuotientGroup.eq.2 (mem_stabilizer.2 ?_)
  rw [orbitMap_mk, orbitMap_mk] at hxy
  rw [map_mul, mul_apply_eq_comp, ← hxy, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
    map_one, one_apply_eq_self]

variable {ρ v} in
/-- The orbit map of a vector `v` fixed by every element of `G` is constant: every coset is sent
to `v`. -/
theorem orbitMap_eq_self_of_forall (hv : ∀ g, ρ g v = v) (x : G ⧸ ρ.stabilizer v) :
    ρ.orbitMap v x = v := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [orbitMap_mk, hv]

/-- In a trivial representation the orbit map is constant: every coset is sent to `v`. -/
@[simp]
theorem orbitMap_eq_self [ρ.IsTrivial] (x : G ⧸ ρ.stabilizer v) : ρ.orbitMap v x = v :=
  orbitMap_eq_self_of_forall (fun g ↦ isTrivial_apply ρ g v) x

variable {ρ v} in
/-- The orbit of a vector `v` fixed by every element of `G` is a point: its stabilizer is `⊤`, so
there is only one coset. -/
theorem subsingleton_quotient_stabilizer_of_forall (hv : ∀ g, ρ g v = v) :
    Subsingleton (G ⧸ ρ.stabilizer v) := by
  rw [stabilizer_eq_top_of_forall hv]
  exact QuotientGroup.subsingleton_quotient_top

/-- In a trivial representation the orbit of `v` is a point: its stabilizer is `⊤`, so there is
only one coset. -/
instance subsingleton_quotient_stabilizer [ρ.IsTrivial] : Subsingleton (G ⧸ ρ.stabilizer v) :=
  subsingleton_quotient_stabilizer_of_forall fun g ↦ isTrivial_apply ρ g v

/-- The range of the orbit map is the orbit `{ρ g v | g ∈ G}` of `v`. -/
theorem range_orbitMap : Set.range (ρ.orbitMap v) = Set.range fun g : G ↦ ρ g v :=
  (QuotientGroup.mk_surjective.range_comp (ρ.orbitMap v)).symm

variable {ρ v} in
/-- The orbit of a vector `v` fixed by every element of `G` is the point `v`. -/
theorem range_orbitMap_eq_singleton_of_forall (hv : ∀ g, ρ g v = v) :
    Set.range (ρ.orbitMap v) = {v} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨(1 : G), orbitMap_eq_self_of_forall hv _⟩,
    fun _ ⟨x, hx⟩ ↦ hx ▸ orbitMap_eq_self_of_forall hv x⟩

/-- In a trivial representation the orbit of `v` is the point `v`. -/
@[simp]
theorem range_orbitMap_eq_singleton [ρ.IsTrivial] : Set.range (ρ.orbitMap v) = {v} :=
  range_orbitMap_eq_singleton_of_forall fun g ↦ isTrivial_apply ρ g v

/-- The orbit of `v` is invariant: `ρ g w` lies on it exactly when `w` does. -/
theorem apply_mem_range_orbitMap_iff (g : G) (w : V) :
    ρ g w ∈ Set.range (ρ.orbitMap v) ↔ w ∈ Set.range (ρ.orbitMap v) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨g⁻¹ • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨g • x, ?_⟩⟩
  · simp [orbitMap_smul, hx, ← mul_apply_eq_comp, ← map_mul]
  · rw [orbitMap_smul, hx]

variable {ρ v} in
/-- The orbit of a point `w` on the orbit of `v` is the orbit of `v`. -/
theorem range_orbitMap_eq_of_mem_range {w : V} (hw : w ∈ Set.range (ρ.orbitMap v)) :
    Set.range (ρ.orbitMap w) = Set.range (ρ.orbitMap v) := by
  obtain ⟨x, rfl⟩ := hw
  induction x using QuotientGroup.induction_on with | H g =>
  rw [orbitMap_mk, range_orbitMap, range_orbitMap]
  -- `ρ h (ρ g v) = ρ (h g) v`, and `ρ h v = ρ (h g⁻¹) (ρ g v)`.
  refine Set.ext fun u ↦ ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, ?_⟩⟩ <;>
    rw [← hh] <;> simp [← mul_apply_eq_comp, ← map_mul]

variable {v} in
/-- For a subgroup `H` fixing `v`, the vector `ρ g v` can be computed at the chosen representative
of the coset `g H`. -/
theorem apply_out_mk_of_le_stabilizer {H : Subgroup G} (hv : H ≤ ρ.stabilizer v) (g : G) :
    ρ (g : G ⧸ H).out v = ρ g v :=
  QuotientGroup.apply_out_mk (f := fun x ↦ ρ x v) (fun x k hk ↦ by
    rw [map_mul, mul_apply_eq_comp, mem_stabilizer.1 (hv hk)]) g

/-- The sum over the orbit of `v` is the sum over the cosets of its stabilizer. -/
theorem finsum_mem_range_eq_finsum_out :
    ∑ᶠ w ∈ Set.range fun g : G ↦ ρ g v, w = ∑ᶠ q : G ⧸ ρ.stabilizer v, ρ q.out v := by
  rw [← range_orbitMap, finsum_mem_range (ρ.orbitMap_injective v)]
  refine finsum_congr fun q ↦ ?_
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  exact ρ.orbitMap_mk v _

/-- **Orbit–stabilizer**: the orbit of `v` has as many points as the cosets of its stabilizer. -/
theorem natCard_range_eq_index_stabilizer :
    Nat.card (Set.range fun g : G ↦ ρ g v) = (ρ.stabilizer v).index := by
  rw [← range_orbitMap, Nat.card_range_of_injective (ρ.orbitMap_injective v), Subgroup.index]

end OrbitMap

section Semiring

variable {R G M : Type*} [Semiring R] [Group G] [AddCommMonoid M] [Module R M]
  (ρ : Representation R G M)

/-- The pointwise stabilizer of the `R`-linear span of `s` equals the pointwise stabilizer of
`s`. -/
@[simp] theorem biInf_stabilizer_span (s : Set M) :
    (⨅ v ∈ Submodule.span R s, ρ.stabilizer v) = ⨅ v ∈ s, ρ.stabilizer v := by
  refine le_antisymm (le_iInf₂ fun v hv ↦ iInf₂_le v (Submodule.subset_span hv)) (le_iInf₂ ?_)
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact iInf₂_le x hx
  | zero => simp [stabilizer_zero]
  | add x y _ _ ihx ihy => exact (le_inf ihx ihy).trans (ρ.le_stabilizer_add x y)
  | smul r x _ ihx => exact ihx.trans (ρ.le_stabilizer_smul r x)

/-- Pulling a representation back along a group homomorphism `f` pulls back point stabilizers by
`Subgroup.comap f`. -/
@[simp] theorem stabilizer_comp {H : Type*} [Group H] (f : H →* G) (v : M) :
    stabilizer (ρ.comp f) v = (ρ.stabilizer v).comap f := rfl

/-- Pushing forward the stabilizer of `v` in `ρ.comp f` along a surjective group homomorphism `f`
recovers `ρ.stabilizer v`. -/
theorem map_stabilizer_comp_of_surjective {H : Type*} [Group H] {f : H →* G}
    (hf : Function.Surjective f) (v : M) :
    (stabilizer (ρ.comp f) v).map f = ρ.stabilizer v := by
  rw [ρ.stabilizer_comp f v, Subgroup.map_comap_eq_self_of_surjective hf]

/-- Pulling back the stabilizer of `v` in a quotient by a trivially acting normal subgroup recovers
`ρ.stabilizer v`. -/
@[simp] theorem comap_mk'_stabilizer_ofQuotient (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] (v : M) :
    ((ρ.ofQuotient S).stabilizer v).comap (QuotientGroup.mk' S) = ρ.stabilizer v := by
  rw [← (ρ.ofQuotient S).stabilizer_comp (QuotientGroup.mk' S) v, ρ.ofQuotient_comp_mk' S]

/-- Pushing `ρ.stabilizer v` forward along the quotient by a trivially acting normal subgroup gives
the stabilizer of `v` in the quotient representation. -/
@[simp] theorem map_mk'_stabilizer (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] (v : M) :
    (ρ.stabilizer v).map (QuotientGroup.mk' S) = (ρ.ofQuotient S).stabilizer v := by
  simpa only [ρ.ofQuotient_comp_mk' S] using
    (ρ.ofQuotient S).map_stabilizer_comp_of_surjective (QuotientGroup.mk'_surjective S) v

/-- **Fixed vectors of a normalised subgroup are stable.** Let `H' ≤ H` be subgroups of `G` and
`σ` a representation of `H`. If `γ ∈ H` normalises `H'`, then `σ(γ)` maps the vectors fixed by
`H'` to vectors fixed by `H'`: `η γ x = γ (γ⁻¹ η γ) x` with `γ⁻¹ η γ ∈ H'`. Unlike
`Representation.le_comap_invariants`, this needs neither a normal subgroup nor additive inverses. -/
theorem apply_inclusion_apply_of_mem_normalizer {H H' : Subgroup G} (h : H' ≤ H)
    (σ : Representation R H M) {γ : H} (hγ : (γ : G) ∈ Subgroup.normalizer (H' : Set G)) {x : M}
    (hx : ∀ η : H', σ (Subgroup.inclusion h η) x = x) (η : H') :
    σ (Subgroup.inclusion h η) (σ γ x) = σ γ x := by
  have hc : (γ : G)⁻¹ * η * γ ∈ H' := (Subgroup.mem_normalizer_iff''.1 hγ η).1 η.property
  have hη : Subgroup.inclusion h η * γ = γ * Subgroup.inclusion h ⟨_, hc⟩ :=
    Subtype.ext <| by simp [mul_assoc]
  rw [← mul_apply_eq_comp, ← map_mul, hη, map_mul, mul_apply_eq_comp, hx]

end Semiring

section InfiniteField

variable {K G V : Type*} [Field K] [Infinite K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] (ρ : Representation K G V)

/-- **General-position witness for a subspace stabilizer.** When a finite group `G` acts linearly on
a vector space `V` over an infinite field `K`, every subspace `U` contains a vector `v ∈ U` whose
stabilizer equals the pointwise stabilizer `⨅ w ∈ U, ρ.stabilizer w` of `U`. -/
theorem exists_mem_stabilizer_eq_biInf (U : Submodule K V) :
    ∃ v ∈ U, ρ.stabilizer v = ⨅ w ∈ U, ρ.stabilizer w := by
  classical
  set H : Subgroup G := ⨅ w ∈ U, ρ.stabilizer w
  let p : {g : G // g ∉ H} → Submodule K U := fun g ↦ (ρ g.val).fixedSubmodule.comap U.subtype
  have hp (g : {g : G // g ∉ H}) : p g ≠ ⊤ := fun htop ↦ g.property <|
    Subgroup.mem_iInf.mpr fun w ↦ Subgroup.mem_iInf.mpr fun hw ↦ by
      simpa [p] using (htop ▸ Submodule.mem_top : (⟨w, hw⟩ : U) ∈ p g)
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨u.val, u.property, le_antisymm (fun g hg ↦ ?_) (iInf₂_le u.val u.property)⟩
  by_contra hgH
  exact hu ⟨g, hgH⟩ (by simpa [p] using hg)

/-- **General-position witness for a set stabilizer.** Over an infinite field, the pointwise
stabilizer of any subset `s` of a representation of a finite group equals the stabilizer of a
single vector in `Submodule.span K s`. -/
theorem exists_mem_span_stabilizer_eq_biInf (s : Set V) :
    ∃ v ∈ Submodule.span K s, ρ.stabilizer v = ⨅ w ∈ s, ρ.stabilizer w := by
  obtain ⟨v, hv, hstab⟩ := ρ.exists_mem_stabilizer_eq_biInf (Submodule.span K s)
  exact ⟨v, hv, hstab.trans (ρ.biInf_stabilizer_span s)⟩

end InfiniteField

variable {K G V : Type*} [Semiring K] [Group G] [AddCommMonoid V] [Module K V]
  (ρ : Representation K G V) in
/-- If the order of `G` is nonzero in `K`, so is the order of the pointwise stabilizer of each
subspace of `V`, for example of each reflecting hyperplane. -/
theorem natCast_natCard_subtype_le_fixedSubmodule_ne_zero (hG : (Nat.card G : K) ≠ 0)
    (H : Submodule K V) : (Nat.card {g : G // H ≤ (ρ g).fixedSubmodule} : K) ≠ 0 := by
  let S : Subgroup G := (fixingSubgroup (Module.End K V)ˣ (H : Set V)).comap ρ.toHomUnits
  have hS (g : G) : g ∈ S ↔ H ≤ (ρ g).fixedSubmodule := by
    simp [S, mem_fixingSubgroup_iff, IsMemLE.le_iff_mem_imp_mem, Units.smul_def]
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hS)]
  exact ne_zero_of_dvd_ne_zero hG (Nat.cast_dvd_cast S.card_subgroup_dvd_card)

end Representation
