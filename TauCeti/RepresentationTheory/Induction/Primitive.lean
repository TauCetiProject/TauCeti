/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Defs.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Pi.Basic
public import TauCeti.RepresentationTheory.Semisimplification
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.GroupTheory.Index.Comap
import TauCeti.GroupTheory.Index.CommutePow
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Imprimitivity
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Semisimple.Induction

/-!
# Weakly and strongly primitive representations

Let `ρ` be a representation of a topological group `G` over a field `k` (or, for weak primitivity,
over any commutative ring). It is *weakly primitive* if it is not isomorphic to a representation
`Ind_H^G σ` induced from a proper open subgroup `H` of finite index, and *strongly primitive* if it
is semisimple and not isomorphic to the semisimplification of a representation induced from a
finite-dimensional representation of a proper open subgroup of finite index.
These are two readings of the hypothesis "the residual representation is primitive" in automorphy
lifting theorems for residually reducible Galois representations: Thorne, Allen–Newton–Thorne and
Newton–Thorne state the weak form, while the strong form compares `ρ` only with semisimplifications
of induced representations. Both depend on `k`: the two-dimensional representation of `S₃` is
strongly primitive over `𝔽₅` but induced from `A₃` over `𝔽₂₅`.

For a semisimple representation of dimension `n` with `n!` invertible in `k` (characteristic zero,
or characteristic `p > n`) the two notions agree. If `ρ` is the semisimplification of `Ind_H^G σ`,
then `[G : H] ≤ n`, the index of the normal core of `H` divides `[G : H]!` and so is invertible in
`k`, and therefore `Ind_H^G (σ^ss)` is semisimple with the composition factors of `Ind_H^G σ`
(`Representation.nonempty_equiv_semisimplification_ind`); so `ρ ≅ Ind_H^G (σ^ss)` is induced. The
bound is sharp: over `𝔽₂` the trivial two-dimensional representation of `C₂` is weakly primitive,
since the regular representation `Ind_1^{C₂} 𝔽₂` is a non-split Jordan block, but it is the
semisimplification of that induced representation.

Weak primitivity of a nonzero finite-dimensional representation depends only on its image: if
`Γ₁` is an open subgroup with `ρ(Γ₁) = ρ(G)`, for instance the absolute Galois group of a finite
extension linearly disjoint from the field cut out by `ρ`, then `ρ` and its restriction to `Γ₁` are
weakly primitive together. Both directions read an induction as a system of imprimitivity inside
the space of `ρ` (`Representation.Equiv.exists_iSup_map_eq_top` and
`Subrepresentation.nonempty_equiv_ind_of_iSup_map_eq_top`), which the two groups share: an
induction from `H` restricts to one from `H ⊓ Γ₁`, and an induction from `H₁ ≤ Γ₁` extends to one
from `H₁ · ker ρ`. The image hypothesis cannot be dropped: over `ℂ` the standard two-dimensional
representation of `S₃` is induced from `A₃`, while its restriction to `A₃`, which has no subgroup
of index two, is weakly primitive.

For a compact group, such as a profinite Galois group, every open subgroup has finite index, so
the finite-index condition only matters for non-compact groups. No continuity is imposed on `σ`:
when `ρ` is continuous for the discrete topology on its space, any `σ` with `ρ ≅ Ind_H^G σ` is
continuous too, since `σ` embeds `H`-equivariantly in the restriction of `ρ` through
`a ↦ ⟦1 ⊗ a⟧` (`Representation.IndV.mk_one_injective`, `Representation.ind_apply_map_mk_one`).
In both definitions `σ` ranges over representations on modules in the universe of the space of
`ρ`; this loses nothing (`Representation.not_isWeaklyPrimitive_of_equiv_ind` and
`Representation.not_isStronglyPrimitive_of_equiv_semisimplification_ind` accept `σ` in any
universe).

## Main definitions

* `Representation.IsWeaklyPrimitive`: `ρ` is not induced from a proper open subgroup of finite
  index.
* `Representation.IsStronglyPrimitive`: `ρ` is semisimple and not the semisimplification of a
  representation induced from a finite-dimensional representation of a proper open subgroup of
  finite index.

## Main statements

* `Representation.not_isWeaklyPrimitive_of_equiv_ind` and
  `Representation.not_isWeaklyPrimitive_ind`: a representation induced from a proper open
  subgroup of finite index is not weakly primitive.
* `Representation.not_isStronglyPrimitive_of_equiv_semisimplification_ind` and
  `Representation.not_isStronglyPrimitive_semisimplification_ind`: the semisimplification of a
  representation induced from a finite-dimensional representation of a proper open subgroup of
  finite index is not strongly primitive.
* `Representation.IsStronglyPrimitive.isWeaklyPrimitive`: strong primitivity implies weak
  primitivity for finite-dimensional representations.
* `Representation.isWeaklyPrimitive_of_finrank_eq_one` and
  `Representation.isStronglyPrimitive_of_finrank_eq_one`: one-dimensional representations are
  weakly and strongly primitive.
* `Representation.isWeaklyPrimitive_pi_ofLinearCharacter`: a sum `χ₁ ⊕ ⋯ ⊕ χₙ` of `n ≥ 1`
  characters whose ratios `χᵢ / χⱼ` (`i ≠ j`) all have order greater than `n` is weakly
  primitive.
* `Representation.IsWeaklyPrimitive.isStronglyPrimitive` and
  `Representation.isWeaklyPrimitive_iff_isStronglyPrimitive_of_finrank_lt`: for a semisimple
  representation of dimension `n` with `n!` invertible in `k`, in particular when `k` has
  characteristic `p > n`, weak and strong primitivity agree.
* `Representation.IsWeaklyPrimitive.of_comp_subtype`,
  `Representation.IsWeaklyPrimitive.comp_subtype` and
  `Representation.isWeaklyPrimitive_comp_subtype_iff`: a nonzero finite-dimensional
  representation and its restriction to an open subgroup `Γ₁` with `ρ(Γ₁) = ρ(G)` are weakly
  primitive together.

## References

* J. A. Thorne, *Automorphy lifting for residually reducible l-adic Galois representations*,
  J. Amer. Math. Soc. 28 (2015), Theorem 7.1(5); the proof of Theorem 7.1 uses the invariance of
  primitivity under image-preserving restriction.
* P. B. Allen, J. Newton, J. A. Thorne, *Automorphy lifting for residually reducible l-adic Galois
  representations, II*, Compos. Math. 156 (2020), Theorem 1.1(7), and Lemma 5.2, whose proof
  uses the same invariance.
* J. Newton, J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  Publ. Math. IHÉS 134 (2021), §5 and Lemma 5.1, whose proof is followed for
  `Representation.isWeaklyPrimitive_pi_ofLinearCharacter`.
-/

public section

universe w

namespace Representation

section CommRing

variable {k G : Type*} {V : Type w} [CommRing k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

/-- A representation `ρ` of a topological group `G` is **weakly primitive** if it is not isomorphic
to `Ind_H^G σ` for any proper open subgroup `H` of finite index and any representation `σ` of `H`.
Here `σ` ranges over representations on modules in the universe of the space of `ρ`, which loses
nothing by `Representation.not_isWeaklyPrimitive_of_equiv_ind`. -/
def IsWeaklyPrimitive (ρ : Representation k G V) : Prop :=
  ∀ ⦃H : Subgroup G⦄, IsOpen (H : Set G) → H ≠ ⊤ → ∀ [H.FiniteIndex] (W : Type w)
    [AddCommGroup W] [Module k W] (σ : Representation k H W), IsEmpty (ρ.Equiv (ind H.subtype σ))

variable {ρ : Representation k G V}

theorem isWeaklyPrimitive_iff : ρ.IsWeaklyPrimitive ↔ ∀ ⦃H : Subgroup G⦄, IsOpen (H : Set G) →
    H ≠ ⊤ → ∀ [H.FiniteIndex] (W : Type w) [AddCommGroup W] [Module k W]
    (σ : Representation k H W), IsEmpty (ρ.Equiv (ind H.subtype σ)) :=
  Iff.rfl

/-- **A representation induced from a proper open subgroup of finite index is not weakly
primitive**, whatever the universe of the inducing representation. -/
theorem not_isWeaklyPrimitive_of_equiv_ind {H : Subgroup G} (hH : IsOpen (H : Set G))
    (hne : H ≠ ⊤) [H.FiniteIndex] {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k H W} (e : ρ.Equiv (ind H.subtype σ)) : ¬ρ.IsWeaklyPrimitive := by
  intro h
  -- Move `σ` to its copy on the subspace `e⁻¹⟦1 ⊗ W⟧` of `V`, a module in the universe of `V`.
  let ε := LinearEquiv.ofInjective (e.symm.toLinearMap ∘ₗ IndV.mk H.subtype σ 1)
    (e.symm.injective.comp (IndV.mk_one_injective H.subtype_injective σ))
  exact (h hH hne _ (σ.transport ε)).false (e.trans (Equiv.ind H.subtype (σ.transportEquiv ε)))

/-- **`Ind_H^G σ` is not weakly primitive** when `H` is a proper open subgroup of finite index. -/
theorem not_isWeaklyPrimitive_ind {H : Subgroup G} (hH : IsOpen (H : Set G)) (hne : H ≠ ⊤)
    [H.FiniteIndex] {W : Type*} [AddCommGroup W] [Module k W] (σ : Representation k H W) :
    ¬(ind H.subtype σ).IsWeaklyPrimitive :=
  not_isWeaklyPrimitive_of_equiv_ind hH hne (.refl _)

/-- Weak primitivity is invariant under equivalence of representations. -/
theorem IsWeaklyPrimitive.of_equiv {V' : Type*} [AddCommGroup V'] [Module k V']
    {ρ' : Representation k G V'} (h : ρ.IsWeaklyPrimitive) (e : ρ.Equiv ρ') :
    ρ'.IsWeaklyPrimitive :=
  fun _ hH hne _ _ _ _ _ ↦ ⟨fun e' ↦ not_isWeaklyPrimitive_of_equiv_ind hH hne (e.trans e') h⟩

end CommRing

section Field

variable {k G : Type*} {V : Type w} [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

/-- A representation `ρ` of a topological group `G` is **strongly primitive** if it is semisimple
and not isomorphic to the semisimplification of `Ind_H^G σ` for any proper open subgroup `H` of
finite index and any finite-dimensional representation `σ` of `H` (on a module in the universe of
the space of `ρ`). -/
def IsStronglyPrimitive (ρ : Representation k G V) : Prop :=
  ρ.IsSemisimpleRepresentation ∧ ∀ ⦃H : Subgroup G⦄, IsOpen (H : Set G) → H ≠ ⊤ →
    ∀ [H.FiniteIndex] (W : Type w) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k H W), IsEmpty (ρ.Equiv (ind H.subtype σ).semisimplification)

variable {ρ : Representation k G V}

theorem isStronglyPrimitive_iff : ρ.IsStronglyPrimitive ↔ ρ.IsSemisimpleRepresentation ∧
    ∀ ⦃H : Subgroup G⦄, IsOpen (H : Set G) → H ≠ ⊤ → ∀ [H.FiniteIndex] (W : Type w)
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (σ : Representation k H W),
    IsEmpty (ρ.Equiv (ind H.subtype σ).semisimplification) :=
  Iff.rfl

theorem IsStronglyPrimitive.isSemisimpleRepresentation (h : ρ.IsStronglyPrimitive) :
    ρ.IsSemisimpleRepresentation :=
  h.1

/-- **The semisimplification of a representation induced from a proper open subgroup of finite
index is not strongly primitive**, whatever the universe of the finite-dimensional inducing
representation. -/
theorem not_isStronglyPrimitive_of_equiv_semisimplification_ind {H : Subgroup G}
    (hH : IsOpen (H : Set G)) (hne : H ≠ ⊤) [H.FiniteIndex] {W : Type*} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] {σ : Representation k H W}
    (e : ρ.Equiv (ind H.subtype σ).semisimplification) : ¬ρ.IsStronglyPrimitive := by
  intro h
  -- `V` and `Ind σ` have the same dimension, so `W` embeds linearly in `V`; move `σ` to its copy
  -- on the image, a module in the universe of `V`.
  have : FiniteDimensional k V := e.symm.toLinearEquiv.finiteDimensional
  let a : IndV H.subtype σ ≃ₗ[k] V := .ofFinrankEq _ _
    (by rw [e.toLinearEquiv.finrank_eq, finrank_semisimplification])
  let ε := LinearEquiv.ofInjective (a.toLinearMap ∘ₗ IndV.mk H.subtype σ 1)
    (a.injective.comp (IndV.mk_one_injective H.subtype_injective σ))
  obtain ⟨f⟩ := nonempty_equiv_semisimplification_of_equiv
    (Equiv.ind H.subtype (σ.transportEquiv ε))
  exact (h.2 hH hne _ (σ.transport ε)).false (e.trans f)

/-- **The semisimplification of `Ind_H^G σ` is not strongly primitive** when `H` is a proper open
subgroup of finite index and `σ` is finite-dimensional. -/
theorem not_isStronglyPrimitive_semisimplification_ind {H : Subgroup G} (hH : IsOpen (H : Set G))
    (hne : H ≠ ⊤) [H.FiniteIndex] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k H W) : ¬(ind H.subtype σ).semisimplification.IsStronglyPrimitive :=
  not_isStronglyPrimitive_of_equiv_semisimplification_ind hH hne (.refl _)

/-- Strong primitivity is invariant under equivalence of representations. -/
theorem IsStronglyPrimitive.of_equiv {V' : Type*} [AddCommGroup V'] [Module k V']
    {ρ' : Representation k G V'} (h : ρ.IsStronglyPrimitive) (e : ρ.Equiv ρ') :
    ρ'.IsStronglyPrimitive :=
  have := h.1
  ⟨e.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.toLinearEquiv.surjective,
    fun _ hH hne _ _ _ _ _ _ ↦
      ⟨fun e' ↦ not_isStronglyPrimitive_of_equiv_semisimplification_ind hH hne (e.trans e') h⟩⟩

/-- **Strong primitivity implies weak primitivity** for a finite-dimensional representation: a
semisimple representation induced from `H` is its own semisimplification. -/
theorem IsStronglyPrimitive.isWeaklyPrimitive [FiniteDimensional k V]
    (h : ρ.IsStronglyPrimitive) : ρ.IsWeaklyPrimitive := by
  intro H hH hne _ W _ _ σ
  refine ⟨fun e ↦ ?_⟩
  have := h.1
  have : FiniteDimensional k (IndV H.subtype σ) := e.toLinearEquiv.finiteDimensional
  have : FiniteDimensional k W :=
    .of_injective (IndV.mk H.subtype σ 1) (IndV.mk_one_injective H.subtype_injective σ)
  have := e.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.toLinearEquiv.surjective
  obtain ⟨f⟩ := (ind H.subtype σ).nonempty_equiv_semisimplification_iff.mpr this
  exact (h.2 hH hne W σ).false (e.trans f.symm)

omit [TopologicalSpace G] in
/-- An index-one subgroup is the whole group: the dimension count behind the primitivity of
one-dimensional representations. -/
private theorem eq_top_of_finrank_indV_eq_one {H : Subgroup G} [H.FiniteIndex] {W : Type*}
    [AddCommGroup W] [Module k W] (σ : Representation k H W)
    (h : Module.finrank k (IndV H.subtype σ) = 1) : H = ⊤ :=
  Subgroup.index_eq_one.mp (Nat.eq_one_of_mul_eq_one_right ((finrank_indV σ).symm.trans h))

/-- **A one-dimensional representation is weakly primitive.** -/
theorem isWeaklyPrimitive_of_finrank_eq_one (hρ : Module.finrank k V = 1) :
    ρ.IsWeaklyPrimitive :=
  fun _ _ hne _ _ _ _ σ ↦
    ⟨fun e ↦ hne (eq_top_of_finrank_indV_eq_one σ (e.toLinearEquiv.finrank_eq.symm.trans hρ))⟩

/-- **A one-dimensional representation is strongly primitive.** -/
theorem isStronglyPrimitive_of_finrank_eq_one (hρ : Module.finrank k V = 1) :
    ρ.IsStronglyPrimitive := by
  have := isIrreducible_of_finrank_eq_one ρ hρ
  refine ⟨inferInstance, fun H _ hne _ _ _ _ _ σ ↦ ⟨fun e ↦ hne ?_⟩⟩
  refine eq_top_of_finrank_indV_eq_one σ ?_
  rw [← (ind H.subtype σ).finrank_semisimplification, ← e.toLinearEquiv.finrank_eq, hρ]

omit [TopologicalSpace G] in
/-- Characters `χᵢ` such that no power `(χᵢ / χⱼ) ^ m` with `i ≠ j` and `0 < m ≤ n` is trivial have
pairwise distinct restrictions to a subgroup `H` of index at most `n`: a ratio trivial on `H` has
order dividing `[G : H]`. -/
private theorem injective_restrict_of_index_le {ι : Type*} {χ : ι → G →* kˣ} {n : ℕ}
    (hχ : ∀ i j, i ≠ j → ∀ m, 0 < m → m ≤ n → (χ i / χ j) ^ m ≠ 1) {H : Subgroup G}
    [H.FiniteIndex] (hidx : H.index ≤ n) :
    Function.Injective fun i ↦ (χ i).comp H.subtype := by
  intro i j hij
  by_contra hij'
  refine hχ i j hij' H.index (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hidx ?_
  have hle : H ≤ (χ i / χ j).ker := fun s hs ↦ by
    have h : χ i s = χ j s := DFunLike.congr_fun hij ⟨s, hs⟩
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, h, div_self']
  refine MonoidHom.ext fun g ↦ ?_
  rw [MonoidHom.pow_apply, ← map_pow, MonoidHom.one_apply]
  exact Subgroup.pow_mem_of_index_dvd _ (Subgroup.index_dvd_of_le hle) g

/-- **A sum of characters with large ratios is weakly primitive.** Let `χ₁, …, χₙ` (`n ≥ 1`) be
characters of `G` such that for `i ≠ j` the ratio `χᵢ / χⱼ` has order greater than `n` (possibly
infinite): no power `(χᵢ / χⱼ) ^ m` with `0 < m ≤ n` is trivial. Then `χ₁ ⊕ ⋯ ⊕ χₙ` is weakly
primitive. -/
theorem isWeaklyPrimitive_pi_ofLinearCharacter {ι : Type*} [Fintype ι] [Nonempty ι]
    (χ : ι → G →* kˣ)
    (hχ : ∀ i j, i ≠ j → ∀ m, 0 < m → m ≤ Fintype.card ι → (χ i / χ j) ^ m ≠ 1) :
    (pi fun i ↦ ofLinearCharacter (χ i)).IsWeaklyPrimitive := by
  classical
  intro H _ hne _ W _ _ σ
  refine ⟨fun e ↦ hne ?_⟩
  -- The coordinate forms of `χ₁ ⊕ ⋯ ⊕ χₙ`, transported to the induced representation, are
  -- eigenforms for the characters `χᵢ`.
  let ψ (i : ι) : IndV H.subtype σ →ₗ[k] k := LinearMap.proj i ∘ₗ e.symm.toLinearMap
  have hψ (i : ι) (g : G) (x : IndV H.subtype σ) :
      ψ i (ind H.subtype σ g x) = χ i g * ψ i x := by
    simpa [ψ] using congrFun (LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) x) i
  -- Their restrictions `fᵢ` to the generators `⟦1 ⊗ w⟧` are `H`-eigenforms on `W`.
  let f (i : ι) : Module.Dual k W := ψ i ∘ₗ IndV.mk H.subtype σ 1
  have hfσ (i : ι) (s : H) (w : W) : f i (σ s w) = χ i s * f i w := by
    -- `f i` is `ψ i` on the generators `⟦1 ⊗ ·⟧`, by definition.
    have := hψ i (H.subtype s) (IndV.mk H.subtype σ 1 w)
    rw [ind_apply_map_mk_one] at this
    simpa only [f, LinearMap.comp_apply, Subgroup.subtype_apply] using this
  -- Each `fᵢ` is nonzero, since `ψᵢ` is a nonzero eigenform.
  have hf (i : ι) : f i ≠ 0 := by
    intro h0
    have hψ0 : ψ i = 0 := IndV.hom_ext_of_comp_mk_one H.subtype (τ := ofLinearCharacter (χ i))
      (fun g ↦ LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply (ψ i), LinearMap.comp_apply _ (ψ i), hψ, ofLinearCharacter_apply])
      (fun _ ↦ by simp) (h0.trans (LinearMap.zero_comp _).symm)
    have : ψ i (e (Pi.single i 1)) = 1 := by simp [ψ]
    simp [hψ0] at this
  -- Dimension count: `n = [G : H] · dim W`.
  have hdim : Fintype.card ι = H.index * Module.finrank k W := by
    rw [← finrank_indV σ, ← e.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hW : 0 < Module.finrank k W :=
    Nat.pos_of_mul_pos_left (hdim ▸ Fintype.card_pos)
  have : FiniteDimensional k W := Module.finite_of_finrank_pos hW
  have hidx : H.index ≤ Fintype.card ι := hdim ▸ Nat.le_mul_of_pos_right _ hW
  -- The restrictions of the `χᵢ` to `H` are pairwise distinct, as `[G : H] ≤ n`.
  have hinj := injective_restrict_of_index_le hχ hidx
  -- Hence the `fᵢ`, eigenforms of the dual of `σ` for the distinct characters `(χᵢ|_H)⁻¹`, are
  -- linearly independent, so `n ≤ dim W` and `[G : H] = 1`.
  have hmem (i : ι) : f i ∈ σ.dual.charEigenspace ((χ i).comp H.subtype)⁻¹ :=
    (mem_charEigenspace_iff _ _).mpr fun s ↦ LinearMap.ext fun w ↦ by
      simp [Module.Dual.transpose_apply, hfσ]
  have hli : LinearIndependent k f := TauCeti.iSupIndep_iInf_eigenspace_unitHom.comp
    (fun _ _ h ↦ hinj (inv_injective h) : Function.Injective fun i ↦ ((χ i).comp H.subtype)⁻¹)
    |>.linearIndependent _ (fun i ↦ charEigenspace_def σ.dual _ ▸ hmem i) hf
  have hcard := hli.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq, hdim] at hcard
  exact Subgroup.index_eq_one.mp (le_antisymm
    (Nat.le_of_mul_le_mul_right (by simpa using hcard) hW)
    (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero))

open Module in
/-- **Weak primitivity implies strong primitivity below the characteristic.** A semisimple
finite-dimensional representation `ρ` whose dimension `n` has `n!` invertible in `k` is strongly
primitive as soon as it is weakly primitive. The hypothesis holds in characteristic zero and in
characteristic `p > n`. -/
theorem IsWeaklyPrimitive.isStronglyPrimitive [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation]
    [NeZero ((finrank k V).factorial : k)] (h : ρ.IsWeaklyPrimitive) : ρ.IsStronglyPrimitive := by
  refine ⟨‹_›, fun H hH hne _ W _ _ _ σ ↦ ⟨fun e ↦ ?_⟩⟩
  have hdim : finrank k V = H.index * finrank k W := by
    rw [e.toLinearEquiv.finrank_eq, finrank_semisimplification, finrank_indV]
  rcases (finrank k W).eq_zero_or_pos with hW | hW
  · -- `V` and `Ind_H^G σ` are both zero, so they are equivalent.
    have : Subsingleton (IndV H.subtype σ) :=
      finrank_zero_iff.mp (by rw [finrank_indV, hW, mul_zero])
    exact not_isWeaklyPrimitive_of_equiv_ind hH hne
      (.mk (.ofFinrankEq V (IndV H.subtype σ) (by rw [hdim, finrank_indV]))
        fun _ ↦ Subsingleton.elim _ _) h
  -- The normal core of `H` has index dividing `[G : H]!`, which divides `n!` as `[G : H] ≤ n`.
  have hidx : H.index ≤ finrank k V := hdim ▸ Nat.le_mul_of_pos_right _ hW
  have : NeZero (H.normalCore.index : k) := ⟨fun h0 ↦ NeZero.ne ((finrank k V).factorial : k) <| by
    obtain ⟨c, hc⟩ := H.index_normalCore_dvd_factorial_index.trans
      (Nat.factorial_dvd_factorial hidx)
    rw [hc, Nat.cast_mul, h0, zero_mul]⟩
  -- So `V ≅ (Ind_H^G σ)^ss ≅ Ind_H^G (σ^ss)` is induced, against weak primitivity.
  obtain ⟨f⟩ := nonempty_equiv_semisimplification_ind σ H.normalCore_le
  exact not_isWeaklyPrimitive_of_equiv_ind hH hne (e.trans f) h

open Module in
/-- **Weak and strong primitivity agree below the characteristic.** Over a field of characteristic
`p`, a semisimple representation of dimension less than `p` is weakly primitive if and only if it
is strongly primitive. -/
theorem isWeaklyPrimitive_iff_isStronglyPrimitive_of_finrank_lt (p : ℕ) [CharP k p]
    [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation] (hp : finrank k V < p) :
    ρ.IsWeaklyPrimitive ↔ ρ.IsStronglyPrimitive := by
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (Nat.ne_zero_of_lt hp)⟩
  have : NeZero ((finrank k V).factorial : k) :=
    ⟨((IsUnit.natCast_factorial_iff_of_charP p).mpr hp).ne_zero⟩
  exact ⟨IsWeaklyPrimitive.isStronglyPrimitive, IsStronglyPrimitive.isWeaklyPrimitive⟩

omit [TopologicalSpace G] in
/-- A spanning subspace with the dimension ratio of a proper subgroup cannot be stable under
the whole group. -/
private theorem ne_top_of_finrank_eq_index_mul {G₀ : Type*} [Group G₀]
    {H₀ : Subgroup G₀} {H : Subgroup G}
    (W : Subrepresentation (ρ.comp H.subtype)) (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤)
    (hn : 0 < Module.finrank k V)
    (hdim : Module.finrank k V = H₀.index * Module.finrank k W.toSubmodule)
    (hne : H₀ ≠ ⊤) : H ≠ ⊤ := by
  intro htop
  subst H
  have hle := W.finrank_le_index_mul_finrank_of_iSup_map_eq_top hW
  rw [Subgroup.index_top, one_mul] at hle
  have hd : 0 < Module.finrank k W.toSubmodule := Nat.pos_of_mul_pos_left (hdim ▸ hn)
  apply hne (Subgroup.index_eq_one.1 (le_antisymm ?_
    (Nat.pos_of_mul_pos_right (hdim ▸ hn))))
  exact Nat.le_of_mul_le_mul_right (by rwa [one_mul, ← hdim]) hd

omit [TopologicalSpace G] in
/-- A subgroup `Γ₁` with `ρ(Γ₁) = ρ(G)` moves a subspace to the same translates as `G` does. -/
private theorem iSup_map_comp_subtype_eq {Γ₁ : Subgroup G}
    (him : MonoidHom.mrange (ρ.comp Γ₁.subtype) = MonoidHom.mrange ρ) (W : Submodule k V) :
    ⨆ g₁, W.map (ρ.comp Γ₁.subtype g₁) = ⨆ g, W.map (ρ g) := by
  have hrange : Set.range (ρ.comp Γ₁.subtype) = Set.range ρ := by
    rw [← MonoidHom.coe_mrange, him, MonoidHom.coe_mrange]
  rw [← iSup_range' (fun x ↦ W.map x), hrange]
  exact iSup_range' (fun x ↦ W.map x) ρ

open Module in
/-- **Weak primitivity descends from an image-preserving subgroup.** If `ρ` is a nonzero
finite-dimensional representation of `G` and `Γ₁` is a subgroup with `ρ(Γ₁) = ρ(G)` on which `ρ`
restricts to a weakly primitive representation, then `ρ` is weakly primitive: an induction from
`H` restricts to an induction from `H ⊓ Γ₁`. -/
theorem IsWeaklyPrimitive.of_comp_subtype [FiniteDimensional k V] [Nontrivial V]
    {Γ₁ : Subgroup G} (him : MonoidHom.mrange (ρ.comp Γ₁.subtype) = MonoidHom.mrange ρ)
    (h : IsWeaklyPrimitive (ρ.comp Γ₁.subtype)) : ρ.IsWeaklyPrimitive := by
  intro H hH hne _ U _ _ σ
  refine ⟨fun e ↦ ?_⟩
  -- The image `W` of `σ` is a system of imprimitivity for `ρ` over `H` ...
  obtain ⟨W, hW, hdim⟩ := e.exists_iSup_map_eq_top
  -- ... and also for the restriction of `ρ` over `H₁ = H ⊓ Γ₁`, of index at most `[G : H]`.
  let H₁ := H.subgroupOf Γ₁
  let W₁ : Subrepresentation ((ρ.comp Γ₁.subtype).comp H₁.subtype) :=
    ⟨W.toSubmodule, fun h₁ _ hv ↦ W.apply_mem_toSubmodule ⟨h₁, h₁.property⟩ hv⟩
  have hW₁ : ⨆ g₁, W₁.toSubmodule.map (ρ.comp Γ₁.subtype g₁) = ⊤ :=
    (iSup_map_comp_subtype_eq him _).trans hW
  have hidx : H₁.index ≤ H.index := by
    -- `subgroupOf` is the preimage under the subgroup inclusion.
    simpa only [H₁, Subgroup.subgroupOf] using H.index_comap_le Γ₁.subtype
  have hne₁ : H₁ ≠ ⊤ := ne_top_of_finrank_eq_index_mul W₁ hW₁ finrank_pos hdim hne
  obtain ⟨e₁⟩ := W₁.nonempty_equiv_ind_of_iSup_map_eq_top hW₁
    ((Nat.mul_le_mul_right _ hidx).trans hdim.ge)
  exact (h (hH.preimage continuous_subtypeVal) hne₁ _ W₁.toRepresentation).false e₁

open Module in
/-- **Weak primitivity restricts to an open image-preserving subgroup.** If `ρ` is a nonzero
finite-dimensional weakly primitive representation of `G` and `Γ₁` is an open subgroup with
`ρ(Γ₁) = ρ(G)`, then the restriction of `ρ` to `Γ₁` is weakly primitive: an induction from
`H₁ ≤ Γ₁` extends to an induction from the open subgroup `H₁ · ker ρ` of `G`. -/
theorem IsWeaklyPrimitive.comp_subtype [SeparatelyContinuousMul G] [FiniteDimensional k V]
    [Nontrivial V] {Γ₁ : Subgroup G} (hΓ₁ : IsOpen (Γ₁ : Set G))
    (him : MonoidHom.mrange (ρ.comp Γ₁.subtype) = MonoidHom.mrange ρ)
    (h : ρ.IsWeaklyPrimitive) : IsWeaklyPrimitive (ρ.comp Γ₁.subtype) := by
  intro H₁ hH₁ hne _ U _ _ σ
  refine ⟨fun e ↦ ?_⟩
  -- The image `W₁` of `σ` is a system of imprimitivity for the restriction of `ρ` over `H₁`.
  obtain ⟨W₁, hW₁, hdim₁⟩ := e.exists_iSup_map_eq_top
  -- `Γ₁` maps onto `G ⧸ ker ρ`; let `H` be the preimage in `G` of the image of `H₁`.
  let f : Γ₁ →* G ⧸ MonoidHom.ker ρ := (QuotientGroup.mk' (MonoidHom.ker ρ)).comp Γ₁.subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨g₁, hg₁⟩ := MonoidHom.mem_mrange.1
      (him ▸ MonoidHom.mem_mrange.2 ⟨g, rfl⟩ : ρ g ∈ MonoidHom.mrange (ρ.comp Γ₁.subtype))
    exact ⟨g₁, QuotientGroup.eq.2 ((MonoidHom.eq_iff ρ).1 hg₁.symm)⟩
  let H : Subgroup G := (H₁.map f).comap (QuotientGroup.mk' (MonoidHom.ker ρ))
  have hH (g : G) (hg : g ∈ H) : ∃ h₁ ∈ H₁, ρ g = ρ (h₁ : G) := by
    obtain ⟨h₁, hh₁, he⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hg)
    exact ⟨h₁, hh₁, (MonoidHom.eq_iff ρ).2 (QuotientGroup.eq.1 he)⟩
  -- `H` contains the open subgroup `H₁` of `G`, and `[G : H] ≤ [Γ₁ : H₁]`.
  have hopen : IsOpen (H : Set G) := by
    refine Subgroup.isOpen_mono (H₁ := H₁.map Γ₁.subtype) ?_ ?_
    · rintro _ ⟨h₁, hh₁, rfl⟩
      exact ⟨h₁, hh₁, rfl⟩
    · rw [Subgroup.coe_map, Subgroup.coe_subtype]
      exact hΓ₁.isOpenMap_subtypeVal _ hH₁
  have hidx : H.index = ((H₁.map f).comap f).index := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
      Subgroup.index_comap_of_surjective _ hf]
  have : ((H₁.map f).comap f).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Subgroup.le_comap_map f H₁)
  have : H.FiniteIndex := ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  -- `W₁` is a system of imprimitivity for `ρ` over `H`, as `H` acts through `H₁`.
  let W : Subrepresentation (ρ.comp H.subtype) :=
    ⟨W₁.toSubmodule, fun g _ hv ↦ by
      obtain ⟨h₁, hh₁, hρ⟩ := hH g g.property
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hρ]
      exact W₁.apply_mem_toSubmodule ⟨h₁, hh₁⟩ hv⟩
  have hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤ := (iSup_map_comp_subtype_eq him _).symm.trans hW₁
  have hne' : H ≠ ⊤ := ne_top_of_finrank_eq_index_mul W hW finrank_pos hdim₁ hne
  obtain ⟨e'⟩ := W.nonempty_equiv_ind_of_iSup_map_eq_top hW
    ((Nat.mul_le_mul_right _ (hidx.trans_le (Subgroup.index_antitone
      (Subgroup.le_comap_map f H₁)))).trans hdim₁.ge)
  exact (h hopen hne' _ W.toRepresentation).false e'

/-- **Weak primitivity is invariant under image-preserving restriction.** Let `Γ₁` be an open
subgroup of `G` and `ρ` a nonzero finite-dimensional representation of `G` whose image on `Γ₁` is
its whole image, `ρ(Γ₁) = ρ(G)`. Then the restriction of `ρ` to `Γ₁` is weakly primitive if and
only if `ρ` is. -/
theorem isWeaklyPrimitive_comp_subtype_iff [SeparatelyContinuousMul G] [FiniteDimensional k V]
    [Nontrivial V] {Γ₁ : Subgroup G} (hΓ₁ : IsOpen (Γ₁ : Set G))
    (him : MonoidHom.mrange (ρ.comp Γ₁.subtype) = MonoidHom.mrange ρ) :
    IsWeaklyPrimitive (ρ.comp Γ₁.subtype) ↔ ρ.IsWeaklyPrimitive :=
  ⟨.of_comp_subtype him, .comp_subtype hΓ₁ him⟩

end Field

end Representation
