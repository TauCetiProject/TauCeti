/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.FiniteIndex

/-!
# Finite-dimensional induced representations

This file constructs the finite-dimensional representation induced from a finite-index subgroup.
The main input is a linear equivalence between coinduction and a product indexed by right cosets.
Composing it with Mathlib's finite-index isomorphism from induction to coinduction gives the
dimension formula
`finrank k (Ind_S^G A) = S.index * finrank k A`.
Induction on finite-dimensional representations is packaged both objectwise, as `indFDRep`, and
functorially, as `indFDRepFunctor`, the latter naturally isomorphic to `Rep.indFunctor` under the
forgetful functor to `Rep k G`.

That functor is additive (`indFDRepMap_add`); the general fact it rests on, additivity of induced
intertwiners along an arbitrary group homomorphism, is `Rep.indMap_add` of
`TauCeti.RepresentationTheory.Induction.Basic`. Read through the functor, induction sends an
isomorphism of representations to an isomorphism of the induced ones
(`nonempty_iso_indFDRep`). The induced map on native endomorphism algebras is
`FDRep.indEndAlgHom`; it is injective for every finite-index subgroup.

The coset model `Representation.indVEquivPi` accepts a representation on a module in any
universe; on Mathlib's `Rep.ind S.subtype A` it is `Representation.indVEquivPi A.ρ`, since the
carrier of that abbreviation is `Representation.IndV S.subtype A.ρ`. Over any commutative
ring it shows that induction from a finite-index subgroup preserves finite generation of the
underlying module (`Representation.finite_indV`) and finiteness of the underlying module
(`Rep.finite_ind`), and gives the cardinality formula
`#Ind_S^G A = #A ^ [G : S]` (`Rep.natCard_ind`); with coefficients `ZMod n` this replaces the
dimension formula when `n` is not prime. An induced intertwining map acts coordinatewise in the
coset model (`Representation.IntertwiningMap.indVEquivPi_ind`), so induction from a finite-index
subgroup preserves injectivity and exactness of intertwining maps
(`Representation.IntertwiningMap.ind_injective`, `Representation.IntertwiningMap.ind_exact`);
surjectivity is preserved along any homomorphism (`Representation.IntertwiningMap.ind_surjective`).

The objectwise construction, dimension theorem, and functor on `FDRep` allow the scalar field and
group to live in separate universes. It uses a small model of Mathlib's induced carrier, compared by
`indFDRepForgetEquiv`. The comparison isomorphism and natural isomorphism into Mathlib's `Rep`
category retain a common universe because that category is indexed by one carrier universe. The
corresponding character formula is in `TauCeti.RepresentationTheory.Induction.Character`.

## References

The coset-representative construction below — `rightCosetFactor` together with the two rewriting
lemmas `rightCoset_mk_mul` and `rightCosetFactor_mul` that make it `S`-equivariant, and the proof
plan of building an equivariant function from values at the chosen representatives — is adapted
from the proof of the `PreservesEpimorphisms` instance for `Rep.coindFunctor` in
`Mathlib.RepresentationTheory.Coinduced`, where the same factor appears inline as a local
definition `γ` with auxiliary facts `hmk` and `hγ`. Here it is extracted as standalone API and
used to build the coset equivalence rather than a surjectivity witness.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

namespace Rep

variable {k : Type u} {G : Type v} [Group G] {S : Subgroup G}

section CosetModel

variable [CommRing k]

/-- The element of `S` carrying the chosen representative of the right coset of `g` to `g`. -/
noncomputable def rightCosetFactor (g : G) : S :=
  ⟨g * (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel S)))⁻¹,
    QuotientGroup.rightRel_apply.mp
      (Quotient.eq''.mp (Quotient.out_eq' (Quotient.mk'' g)))⟩

/-- Left multiplication by an element of `S` does not change a right coset. -/
@[simp]
theorem rightCoset_mk_mul (s : S) (g : G) :
    Quotient.mk'' ((s : G) * g) =
      (Quotient.mk'' g : Quotient (QuotientGroup.rightRel S)) :=
  Quotient.eq''.mpr (QuotientGroup.rightRel_apply.mpr (by simp))

/-- The right-coset factor is equivariant under left multiplication by `S`. -/
@[simp]
theorem rightCosetFactor_mul (s : S) (g : G) :
    rightCosetFactor (S := S) ((s : G) * g) = s * rightCosetFactor (S := S) g := by
  ext
  simp [rightCosetFactor, mul_assoc]

/-- The right-coset factor carries the chosen representative back to the original element. -/
@[simp]
theorem rightCosetFactor_mul_out (g : G) : (rightCosetFactor (S := S) g : G) *
        Quotient.out (Quotient.mk'' g :
          Quotient (QuotientGroup.rightRel S)) = g := by
  simp [rightCosetFactor]

/-- At a fixed right coset the subgroup factor is the conjugated group element. -/
theorem rightCosetFactor_eq_of_fixed (S : Subgroup G) (g : G)
    (q : Quotient (QuotientGroup.rightRel S))
    (hfix : Quotient.mk'' (q.out * g) = q) :
    rightCosetFactor (S := S) (q.out * g) =
      ⟨q.out * g * q.out⁻¹, (S.out_mul_mul_out_inv_mem_iff g q).mpr hfix⟩ := by
  apply Subtype.ext
  have h := rightCosetFactor_mul_out (S := S) (q.out * g)
  rw [hfix] at h
  exact eq_mul_inv_of_mul_eq h

/-- The right-coset factor of a chosen representative is trivial. -/
@[simp]
theorem rightCosetFactor_out (q : Quotient (QuotientGroup.rightRel S)) :
    rightCosetFactor (S := S) q.out = 1 := by
  ext
  simp [rightCosetFactor]

/-- Coinduction from a subgroup is linearly equivalent to a product of copies of the original
representation indexed by the right cosets. The forward map evaluates an equivariant function at
the chosen representative of each right coset. -/
noncomputable def coindSubtypeEquivPi (A : Rep.{w} k S) :
    Rep.coind S.subtype A ≃ₗ[k]
      (Quotient (QuotientGroup.rightRel S) → A) where
  toFun f q := f.val q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x :=
    ⟨fun g ↦ A.ρ (rightCosetFactor (S := S) g) (x (Quotient.mk'' g)),
      fun s g ↦ by
        -- Expose the function carried by `coindV` so the two coset rewrites match syntactically.
        change A.ρ (rightCosetFactor (S := S) ((s : G) * g))
          (x (Quotient.mk'' ((s : G) * g))) =
            A.ρ s (A.ρ (rightCosetFactor (S := S) g) (x (Quotient.mk'' g)))
        rw [rightCoset_mk_mul, rightCosetFactor_mul, ← mul_apply_eq_comp, ← map_mul]⟩
  left_inv f := by
    ext g
    have h := f.property (rightCosetFactor (S := S) g)
      (Quotient.out (Quotient.mk'' g :
        Quotient (QuotientGroup.rightRel S)))
    -- Expose `S.subtype` so the representative reconstruction lemma rewrites its argument.
    change f.val ((rightCosetFactor (S := S) g : G) *
      Quotient.out (Quotient.mk'' g :
        Quotient (QuotientGroup.rightRel S))) =
        A.ρ (rightCosetFactor (S := S) g)
          (f.val (Quotient.out (Quotient.mk'' g :
            Quotient (QuotientGroup.rightRel S)))) at h
    simpa only [rightCosetFactor_mul_out] using h.symm
  right_inv x := by
    funext q
    -- Expose the inverse's underlying function before normalizing its chosen representative.
    change A.ρ (rightCosetFactor (S := S) q.out) (x (Quotient.mk'' q.out)) = x q
    rw [rightCosetFactor_out]
    simp

-- `simp` reduces the carrier of the `abbrev` `Rep.coind` in the type argument of a coercion before
-- it looks a term up, so the lemmas evaluating the coset model of coinduction state their
-- left-hand sides through `dsimp% only`, as in #8315.
/-- The coset model evaluates a coinduced function at the chosen representative. -/
@[simp]
theorem coindSubtypeEquivPi_apply (A : Rep.{w} k S)
    (f : Rep.coind S.subtype A) (q : Quotient (QuotientGroup.rightRel S)) :
    (dsimp% only (coindSubtypeEquivPi A f q)) = f.val q.out := by
  rw [coindSubtypeEquivPi]
  rfl

/-- The inverse coset model extends a value from each representative by `S`-equivariance. -/
@[simp]
theorem coindSubtypeEquivPi_symm_apply (A : Rep.{w} k S)
    (x : Quotient (QuotientGroup.rightRel S) → A) (g : G) :
    (dsimp% only (((coindSubtypeEquivPi A).symm x).val g)) =
      A.ρ (rightCosetFactor (S := S) g) (x (Quotient.mk'' g)) := by
  rw [coindSubtypeEquivPi]
  rfl

/-- In the coset model the `G`-action on coinduction is the coordinate permutation
`q ↦ ⟦q.out * g⟧` followed by the action of the coset factor of `q.out * g`.

Not a `simp` lemma: Mathlib's `@[simps]` on `Representation.coind` rewrites
`(Rep.coind φ A).ρ g` to its underlying `LinearMap`, so this left-hand side is not in `simp`
normal form. Mathlib states its own action lemma `Representation.ind_mk` the same way. -/
theorem coindSubtypeEquivPi_ρ_apply (A : Rep.{w} k S) (g : G)
    (f : Rep.coind S.subtype A) (q : Quotient (QuotientGroup.rightRel S)) :
    coindSubtypeEquivPi A ((Rep.coind S.subtype A).ρ g f) q =
      A.ρ (rightCosetFactor (S := S) (q.out * g))
        (coindSubtypeEquivPi A f (Quotient.mk'' (q.out * g))) := by
  have h := f.property (rightCosetFactor (S := S) (q.out * g))
    (Quotient.out (Quotient.mk'' (q.out * g) :
      Quotient (QuotientGroup.rightRel S)))
  -- Expose `S.subtype` so the representative reconstruction lemma rewrites its argument.
  change f.val ((rightCosetFactor (S := S) (q.out * g) : G) *
    Quotient.out (Quotient.mk'' (q.out * g) :
      Quotient (QuotientGroup.rightRel S))) =
      A.ρ (rightCosetFactor (S := S) (q.out * g))
        (f.val (Quotient.out (Quotient.mk'' (q.out * g) :
          Quotient (QuotientGroup.rightRel S)))) at h
  rw [coindSubtypeEquivPi_apply, coindSubtypeEquivPi_apply]
  -- The coinduced action evaluates `f` at `q.out * g`.
  change f.val (q.out * g) = _
  simpa only [rightCosetFactor_mul_out] using h

/-- **The coset model of induction**, for a representation `σ` of a finite-index subgroup `S` on a
module in any universe: the carrier of `Ind_S^G σ` is a product of copies of the carrier of `σ`
indexed by the right cosets of `S`. It is the identification of induction with coinduction,
`Representation.indCoindEquiv`, followed by `coindSubtypeEquivPi`. -/
noncomputable def _root_.Representation.indVEquivPi [S.FiniteIndex] {W : Type*} [AddCommGroup W]
    [Module k W] (σ : Representation k S W) :
    Representation.IndV S.subtype σ ≃ₗ[k] (Quotient (QuotientGroup.rightRel S) → W) := by
  letI : DecidableRel (QuotientGroup.rightRel S) := Classical.decRel _
  exact (Representation.indCoindEquiv σ).toLinearEquiv.trans (coindSubtypeEquivPi (Rep.of σ))

/-- The coset model of induction evaluates the coinduced function at the chosen representative of
each right coset.

Not a `simp` lemma: its right-hand side names `Representation.indCoindEquiv`, so rewriting with it
replaces the coset model by the comparison it is built from. -/
theorem _root_.Representation.indVEquivPi_apply [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k S W) (x : Representation.IndV S.subtype σ)
    (q : Quotient (QuotientGroup.rightRel S)) :
    Representation.indVEquivPi σ x q = (Representation.indCoindEquiv σ x).val q.out := by
  obtain rfl : ‹DecidableRel (QuotientGroup.rightRel S)› = Classical.decRel _ :=
    Subsingleton.elim _ _
  rfl

/-- The coset model of induction sends the generator `⟦g ⊗ a⟧` to Mathlib's auxiliary function
supported on the right coset of `g`, evaluated at the chosen representatives.

Not a `simp` lemma: like `TauCeti.indToCoind_mk`, it exposes a decidability instance and Mathlib's
auxiliary function, so it is kept for explicit rewriting. -/
theorem _root_.Representation.indVEquivPi_mk [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k S W) (g : G) (a : W) (q : Quotient (QuotientGroup.rightRel S)) :
    Representation.indVEquivPi σ (Representation.IndV.mk S.subtype σ g a) q =
      _root_.Rep.indToCoindAux (Rep.of σ) g a q.out := by
  rw [Representation.indVEquivPi_apply, Representation.indCoindEquiv_apply]
  exact congrFun (TauCeti.indToCoind_mk (A := _root_.Rep.of σ) g a) q.out

/-- The inverse coset model of induction extends by `S`-equivariance and then transports back
along `Representation.indCoindEquiv`.

Not a `simp` lemma, for the same reason as `Representation.indVEquivPi_apply`. -/
theorem _root_.Representation.indVEquivPi_symm_apply [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k S W) (x : Quotient (QuotientGroup.rightRel S) → W) :
    (Representation.indVEquivPi σ).symm x =
      (Representation.indCoindEquiv σ).symm ((coindSubtypeEquivPi (Rep.of σ)).symm x) := by
  obtain rfl : ‹DecidableRel (QuotientGroup.rightRel S)› = Classical.decRel _ :=
    Subsingleton.elim _ _
  rfl

/-- **Induction from a finite-index subgroup preserves torsion-freeness** of the
underlying module, for a representation on a module in any universe: in the coset
model (`Representation.indVEquivPi`) the induced carrier is a product of copies of
the original carrier. Stated as a lemma rather than an instance: torsion-freeness
of an induced carrier is consumed explicitly, and a global instance would add a
search rule for every `Module.IsTorsionFree` goal on an `IndV` carrier. -/
theorem _root_.Representation.isTorsionFree_indV [S.FiniteIndex] {W : Type*}
    [AddCommGroup W] [Module k W] [Module.IsTorsionFree k W]
    (σ : Representation k S W) :
    Module.IsTorsionFree k (Representation.IndV S.subtype σ) :=
  (Representation.indVEquivPi σ).injective.moduleIsTorsionFree _
    (fun c x ↦ by simp)

/-- **Induction from a finite-index subgroup preserves finiteness** of the underlying module, for
a representation on a module in any universe. -/
instance _root_.Representation.finite_indV [S.FiniteIndex] {W : Type*} [AddCommGroup W]
    [Module k W] [Module.Finite k W] (σ : Representation k S W) :
    Module.Finite k (Representation.IndV S.subtype σ) :=
  have : Finite (Quotient (QuotientGroup.rightRel S)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
  .equiv (Representation.indVEquivPi σ).symm

/-- In the coset model of induction the `G`-action is the coordinate permutation
`q ↦ ⟦q.out * g⟧` followed by the action of the coset factor of `q.out * g`. This is the form a
trace computation over the coset model consumes.

Not a `simp` lemma, for the same reason as `coindSubtypeEquivPi_ρ_apply`: `@[simps]` on
`Representation.ind` takes `Representation.ind φ σ g` out of `simp` normal form. -/
theorem _root_.Representation.indVEquivPi_ind_apply [S.FiniteIndex] {W : Type*}
    [AddCommGroup W] [Module k W] (σ : Representation k S W) (g : G)
    (x : Representation.IndV S.subtype σ) (q : Quotient (QuotientGroup.rightRel S)) :
    Representation.indVEquivPi σ (Representation.ind S.subtype σ g x) q =
      σ (rightCosetFactor (S := S) (q.out * g))
        (Representation.indVEquivPi σ x (Quotient.mk'' (q.out * g))) := by
  let : DecidableRel (QuotientGroup.rightRel S) := Classical.decRel _
  -- Unfold the coset model to coinduction followed by its coset model.
  change coindSubtypeEquivPi (Rep.of σ) (Representation.indCoindEquiv σ (Representation.ind
      S.subtype σ g x)) q = σ _ (coindSubtypeEquivPi (Rep.of σ) (Representation.indCoindEquiv σ x)
      (Quotient.mk'' (q.out * g)))
  rw [← Representation.Equiv.coe_toIntertwiningMap,
    Representation.IntertwiningMap.isIntertwining, Representation.Equiv.coe_toIntertwiningMap]
  exact coindSubtypeEquivPi_ρ_apply (Rep.of σ) g _ q

/-- Conjugating induction into its right-coset coordinates gives a weighted permutation of the
coordinates: the permutation `S.rightCosetPerm g` followed by the action of the coset factor of
`q.out * g` on the coordinate at `q`. -/
theorem _root_.Representation.indVEquivPi_conj_ind_apply [S.FiniteIndex] {W : Type*}
    [AddCommGroup W] [Module k W] (σ : Representation k S W) (g : G)
    (x : Quotient (QuotientGroup.rightRel S) → W) (q : Quotient (QuotientGroup.rightRel S)) :
    (Representation.indVEquivPi σ).conj (Representation.ind S.subtype σ g) x q =
      σ (rightCosetFactor (S := S) (q.out * g)) (x (S.rightCosetPerm g q)) := by
  rw [LinearEquiv.conj_apply_apply, Representation.indVEquivPi_ind_apply,
    LinearEquiv.apply_symm_apply, S.rightCosetPerm_out]

/-- An induced intertwining map acts coordinatewise in the right-coset model of induction. -/
theorem _root_.Representation.IntertwiningMap.indVEquivPi_ind [S.FiniteIndex] {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {σ : Representation k S V}
    {τ : Representation k S W} (f : Representation.IntertwiningMap σ τ)
    (x : Representation.IndV S.subtype σ) (q : Quotient (QuotientGroup.rightRel S)) :
    Representation.indVEquivPi τ (f.ind S.subtype x) q = f (Representation.indVEquivPi σ x q) := by
  classical
  -- Both sides are linear in `x`, so it suffices to compare them on the generators `⟦g ⊗ a⟧`.
  have hmk (g : G) (a : V) :
      Representation.indVEquivPi τ (f.ind S.subtype (Representation.IndV.mk S.subtype σ g a)) q =
        f (Representation.indVEquivPi σ (Representation.IndV.mk S.subtype σ g a) q) := by
    rw [Representation.IntertwiningMap.ind_mk, Representation.indVEquivPi_mk,
      Representation.indVEquivPi_mk]
    by_cases h : (QuotientGroup.rightRel S).r q.out g
    · -- `q.out = s * g` for some `s : S`, where both sides are `s` acting on the coordinate `a`.
      obtain ⟨s, hs⟩ := h
      rw [← show (s : G) * g = q.out from hs, _root_.Rep.indToCoindAux_mul_snd,
        _root_.Rep.indToCoindAux_mul_snd, _root_.Rep.indToCoindAux_self,
        _root_.Rep.indToCoindAux_self]
      exact (LinearMap.congr_fun (f.isIntertwining' s) a).symm
    · simp [_root_.Rep.indToCoindAux_of_not_rel _ _ _ h]
  exact LinearMap.congr_fun (Representation.IndV.hom_ext
    (f := LinearMap.proj q ∘ₗ (Representation.indVEquivPi τ).toLinearMap ∘ₗ
      (f.ind S.subtype).toLinearMap)
    (g := f.toLinearMap ∘ₗ LinearMap.proj q ∘ₗ (Representation.indVEquivPi σ).toLinearMap) _ _
    fun g ↦ LinearMap.ext (hmk g)) x

/-- An induced morphism acts coordinatewise in the right-coset model of induction. -/
theorem _root_.Rep.indVEquivPi_indMap [S.FiniteIndex]
    {V W : Rep.{max w u} k S} (f : V ⟶ W)
    (x : Rep.ind S.subtype V) (q : Quotient (QuotientGroup.rightRel S)) :
    Representation.indVEquivPi W.ρ ((Rep.indMap S.subtype f).hom x) q =
      f.hom (Representation.indVEquivPi V.ρ x q) := by
  rw [Rep.indMap_hom]
  exact f.hom.indVEquivPi_ind x q

section Exact

variable [S.FiniteIndex] {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup X] [Module k X] {σ : Representation k S V}
  {τ : Representation k S W} {υ : Representation k S X}

/-- **Induction from a finite-index subgroup preserves injectivity** of intertwining maps. -/
theorem _root_.Representation.IntertwiningMap.ind_injective
    (f : Representation.IntertwiningMap σ τ) (hf : Function.Injective f) :
    Function.Injective (f.ind S.subtype) := fun x y hxy ↦
  (Representation.indVEquivPi σ).injective <| funext fun q ↦ hf <| by
    rw [← f.indVEquivPi_ind, ← f.indVEquivPi_ind, hxy]

/-- **Induction from a finite-index subgroup is exact**: it sends an exact pair of intertwining
maps `σ → τ → υ` to an exact pair. -/
theorem _root_.Representation.IntertwiningMap.ind_exact (f : Representation.IntertwiningMap σ τ)
    (g : Representation.IntertwiningMap τ υ) (hfg : Function.Exact f g) :
    Function.Exact (f.ind S.subtype) (g.ind S.subtype) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · -- Lift each coordinate of `y` in the coset model along `f`.
    have (q : Quotient (QuotientGroup.rightRel S)) : ∃ a, f a = Representation.indVEquivPi τ y q :=
      (hfg _).mp <| by rw [← g.indVEquivPi_ind, hy, map_zero, Pi.zero_apply]
    choose a ha using this
    refine ⟨(Representation.indVEquivPi σ).symm a,
      (Representation.indVEquivPi τ).injective (funext fun q ↦ ?_)⟩
    rw [f.indVEquivPi_ind, LinearEquiv.apply_symm_apply, ha]
  · rintro ⟨x, rfl⟩
    refine (Representation.indVEquivPi υ).injective (funext fun q ↦ ?_)
    rw [g.indVEquivPi_ind, f.indVEquivPi_ind, hfg.apply_apply_eq_zero]
    simp

end Exact

/-- **Induction from a finite-index subgroup preserves finiteness** of the underlying module. -/
instance finite_ind [S.FiniteIndex] (A : Rep.{max w u} k S) [Finite A] :
    Finite (Rep.ind S.subtype A) :=
  have : Finite (Quotient (QuotientGroup.rightRel S)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
  .of_equiv _ (Representation.indVEquivPi A.ρ).symm.toEquiv

/-- **The cardinality of an induced representation**: induction from a subgroup of finite index
raises the cardinality of the underlying module to the power of the index. -/
theorem natCard_ind [S.FiniteIndex] (A : Rep.{max w u} k S) :
    Nat.card (Rep.ind S.subtype A) = Nat.card A ^ S.index := by
  have : Finite (Quotient (QuotientGroup.rightRel S)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
  rw [Nat.card_congr (Representation.indVEquivPi A.ρ).toEquiv, Nat.card_fun,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S), Subgroup.index]

end CosetModel

section Dimension

variable [Field k]

/-- Induction from a finite-index subgroup preserves finite-dimensionality. -/
noncomputable instance finiteDimensional_ind [S.FiniteIndex] (A : Rep.{max w u} k S)
    [FiniteDimensional k A] : FiniteDimensional k (Rep.ind S.subtype A) :=
  Representation.finite_indV A.ρ

/-- **The dimension of an induced representation**, for a representation `σ` of a finite-index
subgroup `S` on a module in any universe: it is the index of `S` times the dimension of `σ`. Both
sides are `0` when `σ` is infinite-dimensional. -/
@[simp]
theorem _root_.Representation.finrank_indV [S.FiniteIndex] {W : Type*} [AddCommGroup W]
    [Module k W] (σ : Representation k S W) :
    Module.finrank k (Representation.IndV S.subtype σ) = S.index * Module.finrank k W := by
  let := S.fintypeQuotientOfFiniteIndex
  let : Fintype (Quotient (QuotientGroup.rightRel S)) := QuotientGroup.fintypeQuotientRightRel
  -- Transfer the computation to the explicit finite product supplied by the coset model.
  rw [LinearEquiv.finrank_eq (Representation.indVEquivPi σ)]
  by_cases hW : FiniteDimensional k W
  · rw [Module.finrank_pi_fintype]
    simp [QuotientGroup.card_quotient_rightRel, Subgroup.index_eq_card]
  · -- An infinite-dimensional factor makes the product infinite-dimensional, so both sides are `0`.
    let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk _ 1
    have hpi : ¬FiniteDimensional k (Quotient (QuotientGroup.rightRel S) → W) := fun _ ↦
      hW (.of_surjective (LinearMap.proj (R := k) (φ := fun _ ↦ W) q) (LinearMap.proj_surjective q))
    rw [Module.finrank_of_not_finite hpi, Module.finrank_of_not_finite hW, mul_zero]

end Dimension

end Rep

/-- The small induced object together with its comparison to Mathlib's induced representation. -/
private structure IndSmallModel {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) where
  object : FDRep k G
  equiv : ((forget₂ (FDRep k G) (Rep k G)).obj object).ρ.Equiv
    (Rep.ind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A)).ρ

/-- Construct the small induced object and comparison equivalence with one choice of shrinking
data. -/
private noncomputable def indSmallModel {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) : IndSmallModel A := by
  let A' := (forget₂ (FDRep k S) (Rep k S)).obj A
  let V := Rep.ind S.subtype A'
  -- The forgotten carrier lies in `u`, so `w := 0` specializes `max w u` to `u`.
  letI : FiniteDimensional k V := Rep.finiteDimensional_ind.{u, v, 0} A'
  -- `FDRep.ofShrink` forgets back to its shrunk carrier definitionally; Mathlib records the same
  -- identification as `FDRep.forget₂_ρ` for rewriting outside this construction.
  exact { object := FDRep.ofShrink V.ρ, equiv := FDRep.ofShrinkEquiv V.ρ }

/-- The finite-dimensional representation induced from a finite-index subgroup. -/
noncomputable def indFDRep {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] (A : FDRep k S) : FDRep k G :=
  (indSmallModel A).object

/-- The small carrier chosen by `indFDRep` is equivariantly linearly equivalent to Mathlib's
possibly universe-large induced representation. -/
noncomputable def indFDRepForgetEquiv {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) :
    ((forget₂ (FDRep k G) (Rep k G)).obj (indFDRep A)).ρ.Equiv
      (Rep.ind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A)).ρ :=
  (indSmallModel A).equiv

/-- Same-universe categorical wrapper around `indFDRepForgetEquiv`: forgetting
finite-dimensionality from `indFDRep` recovers Mathlib's induced representation. -/
noncomputable def indFDRepForgetIso {k G : Type u} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) :
    (forget₂ (FDRep k G) (Rep k G)).obj (indFDRep A) ≅
      Rep.ind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A) :=
  Rep.mkIso (indFDRepForgetEquiv A)

/-- The conjugated induced intertwiner between the forgotten small-carrier models. -/
private noncomputable def indFDRepMapUnderlying {k : Type u} {G : Type v} [Field k]
    [Group G] {S : Subgroup G} [S.FiniteIndex] {A B : FDRep k S} (f : A ⟶ B) :
    (forget₂ (FDRep k G) (Rep k G)).obj (indFDRep A) ⟶
      (forget₂ (FDRep k G) (Rep k G)).obj (indFDRep B) :=
  Rep.ofHom
    ((indFDRepForgetEquiv B).symm.toIntertwiningMap.comp
      ((Rep.indMap S.subtype ((forget₂ (FDRep k S) (Rep k S)).map f)).hom.comp
        (indFDRepForgetEquiv A).toIntertwiningMap))

/-- `indFDRepMapUnderlying` acts pointwise as Mathlib's induced intertwiner conjugated by the
small-carrier comparison equivalences. -/
private theorem indFDRepMapUnderlying_hom_apply {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] {A B : FDRep k S} (f : A ⟶ B)
    (x : (forget₂ (FDRep k G) (Rep k G)).obj (indFDRep A)) :
    (indFDRepMapUnderlying f).hom x =
      (indFDRepForgetEquiv B).symm
        ((Rep.indMap S.subtype ((forget₂ (FDRep k S) (Rep k S)).map f)).hom
          (indFDRepForgetEquiv A x)) :=
  -- This unfolds the single `Rep.ofHom` wrapper of `indFDRepMapUnderlying`. Rewriting with
  -- `Rep.hom_ofHom`, `Representation.IntertwiningMap.comp_apply` and
  -- `Representation.Equiv.coe_toIntertwiningMap` states the same steps but does not elaborate:
  -- `forget₂ (FDRep k G) (Rep k G)` presents the carrier through
  -- `(forget₂ (FGModuleCat k) (ModuleCat k)).mapAction G`, whose `Semiring k` argument comes from
  -- `CommRing` while the statement's comes from `Field`, so each rewrite reports an application
  -- type mismatch on the intertwining maps. Isolating the unfolding here keeps that mismatch out
  -- of the proofs below, which rewrite with this lemma instead.
  rfl

/-- Induction of an intertwiner of finite-dimensional representations, obtained by conjugating
Mathlib's induced intertwiner by the small-carrier comparison equivalences. -/
noncomputable def indFDRepMap {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] {A B : FDRep k S} (f : A ⟶ B) : indFDRep A ⟶ indFDRep B :=
  (forget₂ (FDRep k G) (Rep k G)).preimage (indFDRepMapUnderlying f)

/-- `indFDRepMap` applies Mathlib's induced intertwiner between the two small-carrier comparison
equivalences. -/
@[simp]
theorem forget₂_map_indFDRepMap_apply {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G}
    [S.FiniteIndex] {A B : FDRep k S} (f : A ⟶ B)
    (x : (forget₂ (FDRep k G) (Rep k G)).obj (indFDRep A)) :
    ((forget₂ (FDRep k G) (Rep k G)).map (indFDRepMap f)).hom x =
      (indFDRepForgetEquiv B).symm
      ((Rep.indMap S.subtype ((forget₂ (FDRep k S) (Rep k S)).map f)).hom
        (indFDRepForgetEquiv A x)) := by
  rw [indFDRepMap, Functor.map_preimage, indFDRepMapUnderlying_hom_apply]

/-- After forgetting finite-dimensionality, `indFDRepMap` is Mathlib's induced intertwiner
transported across the small-carrier comparison isomorphisms. -/
theorem forget₂_map_indFDRepMap {k G : Type u} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] {A B : FDRep k S} (f : A ⟶ B) :
    (forget₂ (FDRep k G) (Rep k G)).map (indFDRepMap f) =
      (indFDRepForgetIso A).hom ≫
        (Rep.indFunctor k S.subtype).map ((forget₂ (FDRep k S) (Rep k S)).map f) ≫
          (indFDRepForgetIso B).inv := by
  apply Rep.hom_ext
  ext x
  simp only [FGModuleCat.obj_carrier, Rep.hom_comp,
    Representation.IntertwiningMap.comp_toLinearMap, LinearMap.coe_comp,
    Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply,
    forget₂_map_indFDRepMap_apply, Rep.indFunctor_map]
  -- `Rep.mkIso_hom_hom_apply` and `Rep.mkIso_inv_hom_apply` state the two remaining steps, but
  -- `rw`/`simp` cannot match them: as in `indFDRepMapUnderlying_hom_apply`, the goal's `Semiring k`
  -- comes from `Field` while the lemmas' comes from `CommRing`, so `erw` matches up to instances.
  unfold indFDRepForgetIso
  erw [Rep.mkIso_hom_hom_apply, Rep.mkIso_inv_hom_apply]

/-- **Induction of intertwiners from a finite-index subgroup is additive**,
`indFDRepMap (f + g) = indFDRepMap f + indFDRepMap g`.  This is what makes `indFDRepFunctor` an
additive functor. -/
theorem indFDRepMap_add {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] {A B : FDRep k S} (f g : A ⟶ B) :
    indFDRepMap (f + g) = indFDRepMap f + indFDRepMap g := by
  apply (forget₂ (FDRep k G) (Rep k G)).map_injective
  apply Rep.hom_ext
  ext x
  simp only [Functor.map_add, Rep.add_hom, forget₂_map_indFDRepMap_apply, Rep.indMap_add,
    Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.coe_add,
    Pi.add_apply, map_add]

/-- Induction of finite-dimensional intertwiners commutes with scalar multiplication. -/
@[simp]
theorem indFDRepMap_smul {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] {A B : FDRep k S} (r : k) (f : A ⟶ B) :
    indFDRepMap (r • f) = r • indFDRepMap f := by
  apply (forget₂ (FDRep k G) (Rep k G)).map_injective
  apply Rep.hom_ext
  ext x
  simp only [Functor.map_smul, _root_.Rep.smul_hom, forget₂_map_indFDRepMap_apply,
    _root_.Rep.indMap_smul, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.smul_apply, map_smul]

/-- Induction of intertwiners preserves identities. -/
@[simp]
theorem indFDRepMap_id {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] (A : FDRep k S) : indFDRepMap (𝟙 A) = 𝟙 (indFDRep A) := by
  let A' := (forget₂ (FDRep k S) (Rep k S)).obj A
  have hInd : Rep.indMap S.subtype (𝟙 A') = 𝟙 (Rep.ind S.subtype A') := by
    simpa using (Rep.indFunctor k S.subtype).map_id A'
  apply (forget₂ (FDRep k G) (Rep k G)).map_injective
  apply Rep.hom_ext
  ext x
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  simp [A', hInd]

/-- Induction of intertwiners preserves composition. -/
@[simp]
theorem indFDRepMap_comp {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] {A B C : FDRep k S} (f : A ⟶ B) (g : B ⟶ C) :
    indFDRepMap (f ≫ g) = indFDRepMap f ≫ indFDRepMap g := by
  let f' := (forget₂ (FDRep k S) (Rep k S)).map f
  let g' := (forget₂ (FDRep k S) (Rep k S)).map g
  have hInd : Rep.indMap S.subtype (f' ≫ g') =
      Rep.indMap S.subtype f' ≫ Rep.indMap S.subtype g' := by
    simpa using (Rep.indFunctor k S.subtype).map_comp f' g'
  apply (forget₂ (FDRep k G) (Rep k G)).map_injective
  apply Rep.hom_ext
  ext x
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  simp [hInd, f', g']

/-- Induction from a finite-index subgroup, as a functor on finite-dimensional representations.
It acts on objects as `indFDRep` and on intertwiners as `indFDRepMap`. -/
noncomputable def indFDRepFunctor {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G}
    [S.FiniteIndex] : FDRep k S ⥤ FDRep k G where
  obj A := indFDRep A
  map f := indFDRepMap f
  map_id A := indFDRepMap_id A
  map_comp f g := indFDRepMap_comp f g

/-- `indFDRepFunctor` acts on objects by `indFDRep`. -/
@[simp]
theorem indFDRepFunctor_obj {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) :
    (indFDRepFunctor (k := k) (S := S)).obj A = indFDRep A := by
  -- This theorem exposes the defining object field while the functor itself remains opaque.
  rfl

/-- `indFDRepFunctor` acts on morphisms by `indFDRepMap`. -/
theorem indFDRepFunctor_map {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] {A B : FDRep k S} (f : A ⟶ B) :
    (indFDRepFunctor (k := k) (S := S)).map f =
      eqToHom (indFDRepFunctor_obj A) ≫ indFDRepMap f ≫
        eqToHom (indFDRepFunctor_obj B).symm := by
  -- The transports reconcile the opaque object projections with the types of `indFDRepMap`.
  -- They are not a useful simp normal form, so this projection is intentionally not a simp rule.
  rfl

/-- **Induction from a finite-index subgroup carries isomorphic representations to isomorphic
ones.** -/
theorem nonempty_iso_indFDRep {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] {A B : FDRep k S} (e : A ≅ B) : Nonempty (indFDRep A ≅ indFDRep B) :=
  ⟨(eqToIso (indFDRepFunctor_obj A)).symm ≪≫
    (indFDRepFunctor (k := k) (S := S)).mapIso e ≪≫ eqToIso (indFDRepFunctor_obj B)⟩

/-- **Induction from a finite-index subgroup is an additive functor**, which is what lets it be
passed to the split Grothendieck group in
`TauCeti.RepresentationTheory.RepresentationRing.Induction`. -/
instance indFDRepFunctor_additive {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] : (indFDRepFunctor (k := k) (S := S)).Additive where
  map_add {_ _} f g := indFDRepMap_add f g

/-- Induction from a finite-index subgroup is linear over the coefficient field. -/
instance indFDRepFunctor_linear {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] : (indFDRepFunctor (k := k) (S := S)).Linear k where
  map_smul f r := indFDRepMap_smul r f

/-- Induction from a finite-index subgroup is faithful on finite-dimensional intertwiners. -/
theorem indFDRepMap_injective {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] {A B : FDRep k S} :
    Function.Injective (indFDRepMap : (A ⟶ B) → _) := by
  intro f g h
  apply (forget₂ (FDRep k S) (Rep k S)).map_injective
  apply _root_.Rep.indMap_injective S.subtype_injective
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  have hx := congrArg (fun m : indFDRep A ⟶ indFDRep B ↦ indFDRepForgetEquiv B
    (((forget₂ (FDRep k G) (Rep k G)).map m).hom ((indFDRepForgetEquiv A).symm x))) h
  simpa only [forget₂_map_indFDRepMap_apply, Representation.Equiv.apply_symm_apply,
    Representation.IntertwiningMap.toLinearMap_apply] using hx

/-- Induction from a finite-index subgroup is a faithful functor on finite-dimensional
representations, the functorial form of `indFDRepMap_injective`. -/
instance indFDRepFunctor_faithful {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] : (indFDRepFunctor (k := k) (S := S)).Faithful where
  map_injective h := indFDRepMap_injective h

end TauCeti

namespace FDRep

universe u v

open CategoryTheory TauCeti

variable {k : Type u} {G : Type v} [Field k] [Group G] {H : Subgroup G}

/-- The algebra homomorphism on endomorphisms given by induction from a finite-index subgroup.
Multiplication on both native endomorphism algebras is reverse categorical composition. -/
noncomputable def indEndAlgHom [H.FiniteIndex] (A : FDRep k H) :
    CategoryTheory.End A →ₐ[k] CategoryTheory.End (indFDRep A) :=
  indFDRepFunctor.mapEndAlgHom k A

/-- The endomorphism algebra map acts by the native induction map on intertwiners. -/
@[simp]
theorem indEndAlgHom_asHom [H.FiniteIndex] (A : FDRep k H) (f : CategoryTheory.End A) :
    (A.indEndAlgHom f).asHom = indFDRepMap f.asHom := by
  -- The defining object and map fields of induction identify the functorial map with this model.
  exact indFDRepFunctor.mapEndAlgHom_asHom k A f

/-- Induction from a finite-index subgroup embeds the endomorphism algebra. -/
theorem indEndAlgHom_injective [H.FiniteIndex] (A : FDRep k H) :
    Function.Injective A.indEndAlgHom :=
  (indFDRepFunctor.mapEndAlgHom_injective_iff k A).2 indFDRepFunctor.map_injective

end FDRep

namespace TauCeti

open CategoryTheory

universe u v

/-- Under the forgetful functor to `Rep k G`, `indFDRepFunctor` is naturally isomorphic to
Mathlib's induction functor, componentwise by `indFDRepForgetIso`. -/
noncomputable def indFDRepForgetNatIso {k G : Type u} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] :
    indFDRepFunctor (k := k) (S := S) ⋙ forget₂ (FDRep k G) (Rep k G) ≅
      forget₂ (FDRep k S) (Rep k S) ⋙ Rep.indFunctor k S.subtype :=
  NatIso.ofComponents (fun A ↦ indFDRepForgetIso A) fun {A B} f ↦ by
    -- The projection lemmas cannot rewrite the dependent source and target object casts in this
    -- naturality goal, so expose those definitionally equal objects before simplifying morphisms.
    change (forget₂ (FDRep k G) (Rep k G)).map (indFDRepMap f) ≫
        (indFDRepForgetIso B).hom =
      (indFDRepForgetIso A).hom ≫
        (Rep.indFunctor k S.subtype).map ((forget₂ (FDRep k S) (Rep k S)).map f)
    rw [forget₂_map_indFDRepMap, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- The dimension of an induced representation is the subgroup index times the dimension of the
original representation. -/
@[simp]
theorem finrank_indFDRep {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] (A : FDRep k S) :
    Module.finrank k (indFDRep A) = S.index * Module.finrank k A := by
  rw [← FDRep.finrank_forget₂_obj (indFDRep A),
    LinearEquiv.finrank_eq (indFDRepForgetEquiv A).toLinearEquiv,
    Representation.finrank_indV, FDRep.finrank_forget₂_obj]

end TauCeti
