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
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.CommutePow
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.RepresentationTheory.Induction.Mackey.Supplement
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Semisimple.Induction
import TauCeti.RepresentationTheory.Unipotent.Semisimple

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

In characteristic `p`, when `p` does not divide the dimension of `ρ`, strong primitivity depends
only on the image of `ρ`: for an open subgroup `G₁` with `ρ(G₁) = ρ(G)`, the restriction of `ρ` to
`G₁` is strongly primitive exactly when `ρ` is
(`Representation.isStronglyPrimitive_comp_subtype_iff`). If `ρ` is the semisimplification of
`Ind_H^G σ`, then `[G : H]` divides `dim ρ`, so is prime to `p`, and the kernel of `ρ`, which acts
unipotently on `Ind_H^G σ`, lies in `H` (`Representation.ker_le_of_equiv_semisimplification_ind`).
So `G = G₁ H` and the restriction of `ρ` to `G₁` is the semisimplification of the representation
induced from `H ∩ G₁`. Conversely, a representation `τ` of `H₁ ≤ G₁` with
`ρ|_{G₁} ≅ (Ind_{H₁}^{G₁} τ)^ss` has a semisimplification trivial on `H₁ ∩ ker ρ`, so it extends to
`(ker ρ) H₁`, and Brauer–Nesbitt identifies `ρ` with the semisimplification of the induced
representation. The rank-two example over `𝔽₂` above has `p ∣ n` and lies outside this statement.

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
* `Representation.ker_le_of_equiv_semisimplification_ind`: in characteristic `p`, if
  `ρ ≅ (Ind_H^G σ)^ss` with `σ` nonzero and `p ∤ [G : H]`, the kernel of `ρ` lies in `H`.
* `Representation.isStronglyPrimitive_comp_subtype_iff`: in characteristic `p ∤ dim ρ`, the
  restriction of `ρ` to an open subgroup with the same image is strongly primitive exactly when
  `ρ` is.

## References

* J. A. Thorne, *Automorphy lifting for residually reducible l-adic Galois representations*,
  J. Amer. Math. Soc. 28 (2015), Theorem 7.1(5).
* P. B. Allen, J. Newton, J. A. Thorne, *Automorphy lifting for residually reducible l-adic Galois
  representations, II*, Compos. Math. 156 (2020), Theorem 1.1(7).
* J. Newton, J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  Publ. Math. IHÉS 134 (2021), §5 and Lemma 5.1, whose proof is followed for
  `Representation.isWeaklyPrimitive_pi_ofLinearCharacter`.
* For the dependence on the image only: Thorne (2015), proof of Theorem 7.1, p. 67, and
  Allen–Newton–Thorne (2020), Lemma 5.2 and its proof, use the corresponding step for their
  weak primitivity hypothesis.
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

end Field


section Image

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} (p : ℕ) [Fact p.Prime] [CharP k p]

/-- An element of the kernel of `ρ ≅ (Ind_H^G σ)^ss` acts unipotently on `Ind_H^G σ`, since it
acts trivially on the semisimplification. -/
private theorem isNilpotent_ind_apply_sub_one_of_mem_ker {H : Subgroup G} [H.FiniteIndex]
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {σ : Representation k H W} (e : ρ.Equiv (ind H.subtype σ).semisimplification) {g : G}
    (hg : g ∈ ρ.ker) : IsNilpotent (ind H.subtype σ g - 1) := by
  rw [← isNilpotent_semisimplification_apply_sub_one_iff, MonoidHom.mem_ker.mp (e.ker_eq ▸ hg),
    sub_self]
  exact IsNilpotent.zero

/-- **The kernel of `ρ ≅ (Ind_H^G σ)^ss` lies in `H` when `p ∤ [G : H]`.** Over a field of prime
characteristic `p`, let `ρ` be equivalent to the semisimplification of the representation induced
from a nonzero finite-dimensional representation `σ` of a subgroup `H` of index prime to `p`. Then
every element acting trivially through `ρ` lies in `H`. -/
theorem ker_le_of_equiv_semisimplification_ind {H : Subgroup G} [H.FiniteIndex] {W : Type*}
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]
    {σ : Representation k H W} (hp : ¬ p ∣ H.index)
    (e : ρ.Equiv (ind H.subtype σ).semisimplification) : ρ.ker ≤ H := by
  -- An element of `ker ρ` acts unipotently on `Ind_H^G σ`, so some `p`-power of it acts trivially
  -- there, and the kernel of `Ind_H^G σ` is a normal subgroup contained in `H`.
  refine Subgroup.le_of_not_dvd_index_of_forall_pow_mem (C := (ind H.subtype σ).ker)
    (by simpa using ker_ind_le_range H.subtype_injective σ) hp fun g hg ↦ ?_
  obtain ⟨n, hn⟩ := Module.End.exists_pow_char_pow_eq_one_of_isNilpotent_sub_one (p := p)
    (isNilpotent_ind_apply_sub_one_of_mem_ker e hg)
  exact ⟨n, by rw [MonoidHom.mem_ker, map_pow, hn]⟩

omit [Fact p.Prime] [CharP k p] in
/-- If `ρ ≅ (Ind_H^G σ)^ss` and `p` does not divide the dimension of `ρ`, then `p ∤ [G : H]` and
`σ` is nonzero. -/
private theorem not_dvd_index_and_nontrivial_of_equiv
    (hn : ¬ p ∣ Module.finrank k V) {H : Subgroup G} [H.FiniteIndex] {W : Type*} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] {σ : Representation k H W}
    (e : ρ.Equiv (ind H.subtype σ).semisimplification) : ¬ p ∣ H.index ∧ Nontrivial W := by
  rw [e.toLinearEquiv.finrank_eq, finrank_semisimplification, finrank_indV] at hn
  refine ⟨fun h ↦ hn (dvd_mul_of_dvd_left h _), Module.nontrivial_of_finrank_pos (R := k) ?_⟩
  exact Nat.pos_of_ne_zero fun h ↦ hn (by rw [h, mul_zero]; exact dvd_zero p)

include p in
/-- If `ρ ≅ (Ind_H^G σ)^ss`, the semisimplification of `σ` is trivial on `H ∩ ker ρ`. Every such
element acts unipotently on `σ`, which embeds in the restriction of `Ind_H^G σ` through
`w ↦ ⟦1 ⊗ w⟧`, hence on `σ^ss`. As `H ∩ ker ρ` is normal in `H`, the restriction of `σ^ss` to it is
semisimple, and a semisimple representation by unipotent operators is trivial. -/
private theorem semisimplification_apply_eq_one_of_mem_ker {H : Subgroup G} [H.FiniteIndex]
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {σ : Representation k H W} (e : ρ.Equiv (ind H.subtype σ).semisimplification) (h : H)
    (hh : (h : G) ∈ ρ.ker) : σ.semisimplification h = 1 := by
  let N := ρ.ker.subgroupOf H
  have hunip (n : N) : IsNilpotent (σ (N.subtype n) - 1) := by
    obtain ⟨m, hm⟩ := isNilpotent_ind_apply_sub_one_of_mem_ker e (g := H.subtype (N.subtype n))
      n.property
    refine ⟨m, LinearMap.ext fun w ↦ IndV.mk_one_injective H.subtype_injective σ ?_⟩
    have hcomm : IndV.mk H.subtype σ 1 ∘ₗ (σ (N.subtype n) - 1) =
        (ind H.subtype σ (H.subtype (N.subtype n)) - 1) ∘ₗ IndV.mk H.subtype σ 1 :=
      LinearMap.ext fun w ↦ by
        rw [LinearMap.comp_apply (IndV.mk H.subtype σ 1),
          LinearMap.comp_apply (ind H.subtype σ (H.subtype (N.subtype n)) - 1),
          LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self, map_sub,
          ind_apply_map_mk_one]
    have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm.symm m) w
    rw [LinearMap.comp_apply, hm, LinearMap.zero_apply] at this
    rw [LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply]
    exact this.symm
  have := isSemisimpleRepresentation_comp_subtype σ.semisimplification N
  have htriv := IsSemisimpleRepresentation.eq_trivial_of_forall_pow_expChar_pow_eq_one this
    fun n ↦ Module.End.exists_pow_char_pow_eq_one_of_isNilpotent_sub_one (p := p)
      ((isNilpotent_semisimplification_apply_sub_one_iff σ _).mpr (hunip n))
  exact congrArg (· ⟨h, hh⟩) htriv

open scoped Pointwise in
/-- If every `ρ g` is some `ρ g₁` with `g₁ ∈ G₁` and `H` contains the kernel of `ρ`, then
`G = G₁ H`. -/
private theorem mul_eq_univ_of_ker_le {G₁ H : Subgroup G}
    (himage : ∀ g, ∃ g₁ ∈ G₁, ρ g₁ = ρ g) (hNH : ρ.ker ≤ H) :
    (G₁ : Set G) * (H : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨g₁, hg₁, hg⟩ := himage g
  refine ⟨g₁, hg₁, g₁⁻¹ * g, hNH ?_, mul_inv_cancel_left g₁ g⟩
  rw [MonoidHom.mem_ker, map_mul, ← hg, ← map_mul, inv_mul_cancel, map_one]

/-- A representation `σ` of `H₁ ≤ G₁` trivial on the elements of `H₁` in a normal subgroup `N`
of `G` with `N ∩ G₁ ≤ H₁` extends to `H = N H₁`: there is a subgroup `H ≥ N` with `H ∩ G₁ = H₁`
and a representation of `H` trivial on `N` and restricting to `σ`. Here `H` is the preimage of the
image of `H₁` in `G ⧸ N`, which acts through that image. -/
private theorem exists_extension {G₁ : Subgroup G} {H₁ : Subgroup G₁} {N : Subgroup G} [N.Normal]
    (hN : ∀ g₁ : G₁, (g₁ : G) ∈ N → g₁ ∈ H₁) {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k H₁ W) (hσ : ∀ h : H₁, ((h : G₁) : G) ∈ N → σ h = 1) :
    ∃ (H : Subgroup G) (hH₁ : ∀ g₁ : G₁, g₁ ∈ H₁ ↔ (g₁ : G) ∈ H) (hNH : N ≤ H)
      (τ : Representation k H W), (∀ h : H₁, σ h = τ ⟨h, (hH₁ h).mp h.property⟩) ∧
        ∀ n (hn : n ∈ N), τ ⟨n, hNH hn⟩ = 1 := by
  let π := QuotientGroup.mk' N
  let f : H₁ →* G ⧸ N := π.comp (G₁.subtype.comp H₁.subtype)
  have hf : ∀ h, f h = π ((h : G₁) : G) := fun _ ↦ rfl
  -- `σ`, read in the units of `Module.End k W`, factors through the image `f.range` of `H₁` in
  -- `G ⧸ N`.
  let σ' : f.range →* (Module.End k W)ˣ := f.rangeRestrict.liftOfSurjective
    f.rangeRestrict_surjective ⟨σ.toHomUnits, fun h hh ↦ MonoidHom.mem_ker.mpr (Units.ext (by
      rw [MonoidHom.coe_toHomUnits, Units.val_one]
      refine hσ h ?_
      rwa [MonoidHom.mem_ker, ← Subtype.coe_inj, MonoidHom.coe_rangeRestrict, hf,
        OneMemClass.coe_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hh))⟩
  have hσ' (h : H₁) : (σ' (f.rangeRestrict h) : Module.End k W) = σ h := by
    rw [MonoidHom.liftOfRightInverse_comp_apply, MonoidHom.coe_toHomUnits]
  let H := f.range.comap π
  have hmem (g : G) : g ∈ H ↔ ∃ h : H₁, π ((h : G₁) : G) = π g := Iff.rfl
  have hH₁ (g₁ : G₁) : g₁ ∈ H₁ ↔ (g₁ : G) ∈ H := by
    refine ⟨fun hg ↦ (hmem _).mpr ⟨⟨g₁, hg⟩, rfl⟩, fun hg ↦ ?_⟩
    obtain ⟨h, hh⟩ := (hmem _).mp hg
    have hn : ((h⁻¹ * g₁ : G₁) : G) ∈ N := by
      simpa [π, QuotientGroup.eq] using hh
    simpa using H₁.mul_mem h.property (hN _ hn)
  have hNH : N ≤ H := fun n hn ↦ (hmem n).mpr
    ⟨1, by simp [π, (QuotientGroup.eq_one_iff n).mpr hn]⟩
  let τ : Representation k H W := (Units.coeHom _).comp
    (σ'.comp ((π.comp H.subtype).codRestrict f.range fun h ↦ h.property))
  refine ⟨H, hH₁, hNH, τ, fun h ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← hσ' h]
    exact congrArg (fun x ↦ (σ' x : Module.End k W)) (Subtype.ext rfl)
  · have : (π.comp H.subtype).codRestrict f.range (fun h ↦ h.property) ⟨n, hNH hn⟩ = 1 :=
      Subtype.ext ((QuotientGroup.eq_one_iff n).mpr hn)
    simp only [τ, MonoidHom.comp_apply, this, map_one]

omit [Fact p.Prime] [CharP k p] in
/-- If every `ρ g` is some `ρ g₁` with `g₁ ∈ G₁`, the restriction of `ρ` to `G₁` has the image
of `ρ`. -/
private theorem range_subset_range_comp_subtype {G₁ : Subgroup G}
    (himage : ∀ g, ∃ g₁ ∈ G₁, ρ g₁ = ρ g) : Set.range ρ ⊆ Set.range (ρ.comp G₁.subtype) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨g₁, hg₁, hg⟩ := himage g
  exact ⟨⟨g₁, hg₁⟩, hg⟩

/-- One direction of `Representation.isStronglyPrimitive_comp_subtype_iff`: if `ρ` is the
semisimplification of `Ind_H^G σ`, then `ker ρ ≤ H`, so `G = G₁ H` and, by Brauer–Nesbitt, the
restriction of `ρ` to `G₁` is the semisimplification of the representation induced from
`H ∩ G₁`. -/
private theorem isStronglyPrimitive_of_comp_subtype [TopologicalSpace G] [FiniteDimensional k V]
    (hn : ¬ p ∣ Module.finrank k V) {G₁ : Subgroup G} (himage : ∀ g, ∃ g₁ ∈ G₁, ρ g₁ = ρ g)
    (h : IsStronglyPrimitive (ρ.comp G₁.subtype)) : ρ.IsStronglyPrimitive := by
  have hss : IsSemisimpleRepresentation (ρ.comp G₁.subtype) := h.1
  refine ⟨(G₁.subtype.isSemisimpleRepresentation_comp_iff_of_range_subset ρ
    (range_subset_range_comp_subtype himage)).mp hss, fun H hH hne _ W _ _ _ σ ↦ ⟨fun e ↦ ?_⟩⟩
  obtain ⟨hp, hW⟩ := not_dvd_index_and_nontrivial_of_equiv p hn e
  have hG := mul_eq_univ_of_ker_le himage (ker_le_of_equiv_semisimplification_ind p hp e)
  -- `H₁ = H ∩ G₁` is a proper open subgroup of `G₁` of finite index.
  let H₁ := H.subgroupOf G₁
  have hidx : H₁.index = H.index := Subgroup.relIndex_eq_index_of_mul_eq_univ hG
  have : H₁.FiniteIndex := ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  have hH₁ : IsOpen (H₁ : Set G₁) := hH.preimage continuous_subtypeVal
  have hne₁ : H₁ ≠ ⊤ := fun htop ↦
    hne (Subgroup.index_eq_one.mp (hidx ▸ Subgroup.index_eq_one.mpr htop))
  -- By Brauer–Nesbitt, the restriction of `ρ` to `G₁` is `(Ind_{H₁}^{G₁} σ)^ss`.
  let σ₁ : Representation k H₁ W := σ.comp ((G₁.subtype.comp H₁.subtype).codRestrict H
    fun x ↦ Subgroup.mem_subgroupOf.mp x.property)
  obtain ⟨f⟩ := nonempty_equiv_ind_comp_subtype_of_mul_eq_univ hG
    (fun _ ↦ Subgroup.mem_subgroupOf) σ σ₁ fun _ ↦ rfl
  obtain ⟨e₁⟩ := (nonempty_equiv_semisimplification_iff_charpoly_eq (ρ.comp G₁.subtype)
    (ind H₁.subtype σ₁)).mpr fun g₁ ↦ by
      rw [MonoidHom.comp_apply, e.charpoly_apply_eq, charpoly_semisimplification_apply,
        f.charpoly_apply_eq, MonoidHom.comp_apply]
  obtain ⟨e₂⟩ := (nonempty_equiv_semisimplification_iff (ρ.comp G₁.subtype)).mpr hss
  exact (h.2 hH₁ hne₁ W σ₁).false (e₂.symm.trans e₁)

/-- The other direction of `Representation.isStronglyPrimitive_comp_subtype_iff`: if the restriction
of `ρ` to `G₁` is the semisimplification of `Ind_{H₁}^{G₁} τ`, then `G₁ ∩ ker ρ ≤ H₁`, and `τ^ss`
extends to a representation `τ'` of `H = (ker ρ) H₁` trivial on `ker ρ`. By Brauer–Nesbitt `ρ` is
the semisimplification of `Ind_H^G τ'`. -/
private theorem IsStronglyPrimitive.comp_subtype_of_forall_exists [TopologicalSpace G]
    [SeparatelyContinuousMul G] [FiniteDimensional k V] (hn : ¬ p ∣ Module.finrank k V)
    {G₁ : Subgroup G} (hG₁ : IsOpen (G₁ : Set G)) (himage : ∀ g, ∃ g₁ ∈ G₁, ρ g₁ = ρ g)
    (h : ρ.IsStronglyPrimitive) : IsStronglyPrimitive (ρ.comp G₁.subtype) := by
  refine ⟨(G₁.subtype.isSemisimpleRepresentation_comp_iff_of_range_subset ρ
    (range_subset_range_comp_subtype himage)).mpr h.1, fun H₁ hH₁ hne₁ _ W _ _ _ τ ↦
      ⟨fun e₁ ↦ ?_⟩⟩
  obtain ⟨hp, hW⟩ := not_dvd_index_and_nontrivial_of_equiv p hn e₁
  have hN₁ := ker_le_of_equiv_semisimplification_ind p hp e₁
  -- Extend `τ^ss` across `ker ρ`.
  obtain ⟨H, hH₁H, hNH, τ', hτ', hτ'N⟩ := exists_extension (N := ρ.ker)
    (fun g₁ hg₁ ↦ hN₁ (MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hg₁))) τ.semisimplification
    fun h hh ↦ semisimplification_apply_eq_one_of_mem_ker p e₁ h
      (MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hh))
  have hG := mul_eq_univ_of_ker_le himage hNH
  -- `H` is a proper open subgroup of `G` of finite index.
  have hidx : H₁.index = H.index := by
    rw [show H₁ = H.subgroupOf G₁ from
      Subgroup.ext fun g ↦ (hH₁H g).trans Subgroup.mem_subgroupOf.symm]
    exact Subgroup.relIndex_eq_index_of_mul_eq_univ hG
  have : H.FiniteIndex := ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  have hHopen : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := H₁.map G₁.subtype)
    (fun _ ⟨h, hh, hgh⟩ ↦ hgh ▸ (hH₁H h).mp hh)
    (by rw [Subgroup.coe_map]; exact hG₁.isOpenMap_subtypeVal _ hH₁)
  have hHne : H ≠ ⊤ := fun htop ↦
    hne₁ (Subgroup.index_eq_one.mp (hidx.trans (Subgroup.index_eq_one.mpr htop)))
  -- `Ind_H^G τ'` restricts on `G₁` to `Ind_{H₁}^{G₁} τ^ss` and is trivial on `ker ρ`, so by
  -- Brauer–Nesbitt `ρ ≅ (Ind_H^G τ')^ss`, against the strong primitivity of `ρ`.
  obtain ⟨f⟩ := nonempty_equiv_ind_comp_subtype_of_mul_eq_univ hG hH₁H τ' τ.semisimplification hτ'
  obtain ⟨f'⟩ := nonempty_equiv_semisimplification_ind_semisimplification τ
  have hker := le_ker_ind hNH hτ'N
  obtain ⟨e₂⟩ := (nonempty_equiv_semisimplification_iff_charpoly_eq ρ (ind H.subtype τ')).mpr
    fun g ↦ by
      obtain ⟨g₁, hg₁, hg⟩ := himage g
      have hn : g₁⁻¹ * g ∈ ρ.ker := by
        rw [MonoidHom.mem_ker, map_mul, ← hg, ← map_mul, inv_mul_cancel, map_one]
      rw [← hg, ← mul_inv_cancel_left g₁ g, map_mul (ind H.subtype τ'),
        MonoidHom.mem_ker.mp (hker hn), mul_one]
      calc (ρ g₁).charpoly = ((ind H₁.subtype τ).semisimplification ⟨g₁, hg₁⟩).charpoly :=
            e₁.charpoly_apply_eq ⟨g₁, hg₁⟩
        _ = ((ind H₁.subtype τ.semisimplification) ⟨g₁, hg₁⟩).charpoly := by
            rw [f'.charpoly_apply_eq, charpoly_semisimplification_apply]
        _ = ((ind H.subtype τ') g₁).charpoly := f.charpoly_apply_eq ⟨g₁, hg₁⟩
  obtain ⟨e₃⟩ := ρ.nonempty_equiv_semisimplification_iff.mpr h.1
  exact not_isStronglyPrimitive_of_equiv_semisimplification_ind hHopen hHne (e₃.symm.trans e₂) h

/-- **Strong primitivity depends only on the image, in rank prime to the characteristic.** Let `ρ`
be a finite-dimensional representation of a topological group `G` over a field of prime
characteristic `p` not dividing its dimension, and let `G₁` be an open subgroup with
`ρ(G₁) = ρ(G)`. Then the restriction of `ρ` to `G₁` is strongly primitive if and only if `ρ` is.

Whether `ρ` is the semisimplification of a representation induced from a subgroup `H` of index
dividing `dim ρ` is decided in the image of `ρ`: as `p ∤ [G : H]`, the kernel of `ρ`, which acts
unipotently on the induced representation, lies in `H`
(`Representation.ker_le_of_equiv_semisimplification_ind`). -/
theorem isStronglyPrimitive_comp_subtype_iff [TopologicalSpace G] [SeparatelyContinuousMul G]
    [FiniteDimensional k V] (hn : ¬ p ∣ Module.finrank k V) {G₁ : Subgroup G}
    (hG₁ : IsOpen (G₁ : Set G)) (himage : ρ '' G₁ = Set.range ρ) :
    IsStronglyPrimitive (ρ.comp G₁.subtype) ↔ ρ.IsStronglyPrimitive := by
  have himage' (g : G) : ∃ g₁ ∈ G₁, ρ g₁ = ρ g := by
    obtain ⟨g₁, hg₁, hg⟩ : ρ g ∈ ρ '' G₁ := himage ▸ Set.mem_range_self g
    exact ⟨g₁, hg₁, hg⟩
  exact ⟨isStronglyPrimitive_of_comp_subtype p hn himage',
    IsStronglyPrimitive.comp_subtype_of_forall_exists p hn hG₁ himage'⟩

end Image

end Representation
