/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Functoriality of Tate–Shafarevich kernels

For a field `K`, a family of field extensions `E v` of `K` and a topological representation `A` of
the absolute Galois group `G_K`, Mathlib's `ContinuousCohomology.tateShafarevich E A n` is the
common kernel of the localization maps `Hⁿ(G_K, A) → Hⁿ(G_{E v}, A)`. Each localization map is
restriction along `Field.absoluteGaloisGroup.map`, which chooses an embedding of algebraic closures.

This file shows that the kernel does not depend on these choices, because inner automorphisms act
trivially on cohomology. It follows that the kernel is functorial in all of its data: in the family
of extensions, in the field `K`, and in the coefficients `A`. The first two statements are not
formal, since `Field.absoluteGaloisGroup.map` respects composition only up to conjugation.

For a number field `K` and a set `S` of places, the kernel `Shaⁿ_S(K, A)` of the localization maps
outside `S` is the case of the family of completions `K_v` indexed by `{v // v ∉ S}`.

## Main results

* `TauCeti.ContinuousCohomology.mem_tateShafarevich_iff_of_intertwining`: the kernel can be computed
  with any embeddings of algebraic closures.
* `TauCeti.ContinuousCohomology.tateShafarevich_le_of_algHom`: if every `E' w` contains some `E v`
  over `K`, then the kernel for `E` lies in the kernel for `E'`. In particular the kernel depends
  only on the `K`-isomorphism classes of the extensions
  (`TauCeti.ContinuousCohomology.tateShafarevich_eq_of_algEquiv`).
* `TauCeti.ContinuousCohomology.tateShafarevich_notMem_mono` and
  `TauCeti.ContinuousCohomology.tateShafarevich_notMem_empty`: `Shaⁿ_S ⊆ Shaⁿ_T` for `S ⊆ T`, and
  `Shaⁿ_∅ = Shaⁿ`.
* `TauCeti.ContinuousCohomology.resMap_mem_tateShafarevich`: restriction `Hⁿ(G_K, A) → Hⁿ(G_L, A)`
  maps the kernel over `K` into the kernel over `L`.
* `TauCeti.ContinuousCohomology.coeffMap_mem_tateShafarevich`: a map of coefficients maps the kernel
  into the kernel.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5 and
  Chapter VIII, §6.
* A. Schmidt, K. Wingberg, *Safarevic's theorem on solvable groups as Galois groups*,
  arXiv:math/9809211v1, Definitions 8 and 9.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology

universe u v w

section Group

variable {k : Type*} [Ring k] [TopologicalSpace k] {G H J : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]

/-- **Restriction in two steps along a triangle that commutes up to conjugation.** Let `φ : H → G`,
`ψ : J → H` and `χ : J → G` be continuous homomorphisms such that `χ` is the conjugate of `φ ∘ ψ` by
an element `a` of `G`. Then a class of `Hⁿ(G, X)` restricts to zero along `χ` exactly when its
restriction along `φ` restricts to zero along `ψ`. -/
theorem resMap_hom_apply_eq_zero_iff_of_conj_comp (X : TopRep.{max v w} k G) (a : G)
    (φ : H →ₜ* G) (ψ : J →ₜ* H) (χ : J →ₜ* G) (h : ∀ x, χ x = a⁻¹ * φ (ψ x) * a) {n : ℕ}
    (x : continuousCohomology n X) :
    (resMap χ (𝟙 (TopRep.res (χ : J →* G) X)) n).hom x = 0 ↔
      (resMap ψ (𝟙 (TopRep.res (ψ : J →* H) (TopRep.res (φ : H →* G) X))) n).hom
        ((resMap φ (𝟙 (TopRep.res (φ : H →* G) X)) n).hom x) = 0 := by
  have hcomp : resMap φ (𝟙 (TopRep.res (φ : H →* G) X)) n ≫
      resMap ψ (𝟙 (TopRep.res (ψ : J →* H) (TopRep.res (φ : H →* G) X))) n =
      (resMap (X := X) (φ.comp ψ)
        (𝟙 (TopRep.res (ψ : J →* H) (TopRep.res (φ : H →* G) X))) n :) :=
    (resMap_comp (X := X) φ ψ (𝟙 _) (𝟙 _) n).symm.trans
      (map_congr_of_hom_apply rfl _ _ (fun _ ↦ rfl) n)
  have hx := congr(($hcomp).hom x)
  exact (map_hom_apply_eq_zero_iff_of_conj X a (φ.comp ψ) χ h x).trans
    ⟨fun h0 ↦ hx.trans h0, fun h0 ↦ hx.symm.trans h0⟩

end Group

/-- **Localization in two steps.** For field homomorphisms `K → L → M`, a class of `Hⁿ(G_K, A)` has
zero image in `Hⁿ(G_M, A)` exactly when its image in `Hⁿ(G_L, A)` has zero image in
`Hⁿ(G_M, A)`. -/
theorem resMap_absoluteGaloisGroup_map_eq_zero_iff {K L M : Type u} [Field K] [Field L] [Field M]
    {f : K →+* L} {g : L →+* M} {i : K →+* M} (h : g.comp f = i)
    (A : TopRep.{max u w} ℤ (Field.absoluteGaloisGroup K)) {n : ℕ} (x : continuousCohomology n A) :
    (resMap (Field.absoluteGaloisGroup.map i) (𝟙 _) n).hom x = 0 ↔
      (resMap (Field.absoluteGaloisGroup.map g) (𝟙 _) n).hom
        ((resMap (Field.absoluteGaloisGroup.map f) (𝟙 (TopRep.res
          (Field.absoluteGaloisGroup.map f :
            Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A)) n).hom x) = 0 := by
  subst h
  obtain ⟨a, ha⟩ := exists_absoluteGaloisGroup_map_comp_eq_conj f g
  exact resMap_hom_apply_eq_zero_iff_of_conj_comp A a _ _ _ ha x

variable {K : Type u} [Field K] {V : Type*} (E : V → Type u) [∀ v, Field (E v)]
  [∀ v, Algebra K (E v)] {V' : Type*} (E' : V' → Type u) [∀ w, Field (E' w)]
  [∀ w, Algebra K (E' w)] (A : TopRep.{max u w} ℤ (Field.absoluteGaloisGroup K)) (n : ℕ)

variable {E A n} in
/-- **The Tate–Shafarevich kernel does not depend on the embeddings of algebraic closures.** For
each `v` let `ι v : Kᵃˡᵍ → (E v)ᵃˡᵍ` be any embedding over `K`, and let `φ v : G_{E v} → G_K` be
restriction along `ι v`. Then the kernel consists of the classes that restrict to zero along
every `φ v`. -/
theorem mem_tateShafarevich_iff_of_intertwining
    (ι : ∀ v, AlgebraicClosure K →+* AlgebraicClosure (E v))
    (hι : ∀ v c, ι v (algebraMap K (AlgebraicClosure K) c) =
      algebraMap (E v) (AlgebraicClosure (E v)) (algebraMap K (E v) c))
    (φ : ∀ v, Field.absoluteGaloisGroup (E v) →ₜ* Field.absoluteGaloisGroup K)
    (hφ : ∀ v (g : Field.absoluteGaloisGroup (E v)) (x : AlgebraicClosure K),
      ι v (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (φ v g) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure (E v)/E v)) g (ι v x))
    {x : continuousCohomology n A} :
    x ∈ tateShafarevich E A n ↔ ∀ v, (resMap (φ v) (𝟙 (TopRep.res
      (φ v : Field.absoluteGaloisGroup (E v) →* Field.absoluteGaloisGroup K) A)) n).hom x = 0 :=
  (mem_tateShafarevich E A n x).trans <| forall_congr' fun v ↦ by
    obtain ⟨a, ha⟩ := exists_absoluteGaloisGroup_map_eq_conj _ (ι v) (hι v) (φ v) (hφ v)
    exact map_hom_apply_eq_zero_iff_of_conj A a (φ v) _ ha x

/-! ### Dependence on the family of extensions -/

variable {E E'} in
/-- **The Tate–Shafarevich kernel is monotone in the family of extensions**: if every `E' w`
contains some `E v` over `K`, then a class that vanishes over every `E v` vanishes over every
`E' w`. -/
theorem tateShafarevich_le_of_algHom (h : ∀ w, ∃ v, Nonempty (E v →ₐ[K] E' w)) :
    tateShafarevich E A n ≤ tateShafarevich E' A n := fun x hx ↦
  (mem_tateShafarevich E' A n x).2 fun w ↦ by
    obtain ⟨v, ⟨j⟩⟩ := h w
    exact (resMap_absoluteGaloisGroup_map_eq_zero_iff j.comp_algebraMap A x).2 <|
      (congrArg _ ((mem_tateShafarevich E A n x).1 hx v)).trans (map_zero _)

variable {E E'} in
/-- The Tate–Shafarevich kernel depends only on the `K`-isomorphism classes of the extensions, for
example not on the chosen model of a completion. -/
theorem tateShafarevich_eq_of_algEquiv (e : V ≃ V') (j : ∀ v, E v ≃ₐ[K] E' (e v)) :
    tateShafarevich E A n = tateShafarevich E' A n :=
  le_antisymm
    (tateShafarevich_le_of_algHom A n fun w ↦ by
      obtain ⟨v, rfl⟩ := e.surjective w
      exact ⟨v, ⟨(j v : E v →ₐ[K] E' (e v))⟩⟩)
    (tateShafarevich_le_of_algHom A n fun v ↦
      ⟨e v, ⟨((j v).symm : E' (e v) →ₐ[K] E v)⟩⟩)

/-- **`Shaⁿ_S ⊆ Shaⁿ_T` for `S ⊆ T`**, where `Shaⁿ_S` is the kernel of the localization maps at the
indices outside `S`. -/
theorem tateShafarevich_notMem_mono {S T : Set V} (hST : S ⊆ T) :
    tateShafarevich (fun v : {v // v ∉ S} ↦ E v) A n ≤
      tateShafarevich (fun v : {v // v ∉ T} ↦ E v) A n :=
  tateShafarevich_le_of_algHom A n fun w ↦
    ⟨⟨w, fun hw ↦ w.property (hST hw)⟩, ⟨AlgHom.id K (E w)⟩⟩

/-- **`Shaⁿ_∅ = Shaⁿ`**: outside the empty set, the condition is at every index. -/
theorem tateShafarevich_notMem_empty :
    tateShafarevich (fun v : {v // v ∉ (∅ : Set V)} ↦ E v) A n = tateShafarevich E A n :=
  tateShafarevich_eq_of_algEquiv A n (Equiv.subtypeUnivEquiv Set.notMem_empty)
    fun _ ↦ AlgEquiv.refl

/-! ### Restriction to an extension of the base field, and change of coefficients -/

variable {E A n}

/-- **Restriction preserves Tate–Shafarevich kernels.** Let `L/K` be a field extension with families
of extensions `E v` of `K` and `F w` of `L`, such that for every `w` the map `K → L → F w` factors
through some `E v`. Then the restriction `Hⁿ(G_K, A) → Hⁿ(G_L, A)` maps the kernel for `E` into the
kernel for `F`. For example, `E` and `F` are the completions of number fields. -/
theorem resMap_mem_tateShafarevich {L : Type u} [Field L] [Algebra K L] {W : Type*}
    (F : W → Type u) [∀ w, Field (F w)] [∀ w, Algebra L (F w)]
    (h : ∀ w, ∃ (v : V) (j : E v →+* F w),
      j.comp (algebraMap K (E v)) = (algebraMap L (F w)).comp (algebraMap K L))
    {x : continuousCohomology n A} (hx : x ∈ tateShafarevich E A n) :
    (resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A)) n).hom x ∈
      tateShafarevich F (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) n :=
  (mem_tateShafarevich F _ n _).2 fun w ↦ by
    obtain ⟨v, j, hj⟩ := h w
    exact (resMap_absoluteGaloisGroup_map_eq_zero_iff rfl A x).1 <|
      (resMap_absoluteGaloisGroup_map_eq_zero_iff hj A x).2 <|
        (congrArg _ ((mem_tateShafarevich E A n x).1 hx v)).trans (map_zero _)

/-- **A map of coefficients preserves Tate–Shafarevich kernels**, because it commutes with
localization. -/
theorem coeffMap_mem_tateShafarevich {B : TopRep.{max u w} ℤ (Field.absoluteGaloisGroup K)}
    (a : A ⟶ B) {x : continuousCohomology n A} (hx : x ∈ tateShafarevich E A n) :
    ((continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup K) n).map a).hom x ∈
      tateShafarevich E B n :=
  (mem_tateShafarevich E B n _).2 fun v ↦ by
    let φ := Field.absoluteGaloisGroup.map (algebraMap K (E v))
    have hsq := (_root_.ContinuousCohomology.resNatTrans ℤ φ n).naturality a
    have hA := _root_.ContinuousCohomology.resNatTrans_app_eq_resMap A φ n
    have hB := _root_.ContinuousCohomology.resNatTrans_app_eq_resMap B φ n
    have hx0 : (resMap φ (𝟙 (TopRep.res (φ : Field.absoluteGaloisGroup (E v) →*
      Field.absoluteGaloisGroup K) A)) n).hom x = 0 := (mem_tateShafarevich E A n x).1 hx v
    rw [hA, hB] at hsq
    have h := ConcreteCategory.congr_hom hsq x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact h.trans ((congrArg _ hx0).trans (map_zero _))

end TauCeti.ContinuousCohomology
