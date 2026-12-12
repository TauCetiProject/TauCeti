/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Base change and homotopy invariance of the Gysin map of a tube

Let `Φ : E → X` be a tube around `f : B → X`: an open embedding of the total space of a bundle,
restricting to `f` on the zero section, with `f(B)` closed. Its tubular extension
`Hⁿ(E, E₀) ⟶ Hⁿ(X)` (`TauCeti.tubeExtension`) and its Gysin map `i_!(a) = ext(π^*a ⌣ u)`
(`TauCeti.tubeGysinMap`) are defined through the chosen tube. This file proves how they change
with the tube and along maps of the ambient space, using no smooth structure.

* **Homotopy invariance.** Let `H` be a homotopy from a tube `Φ₀` to a tube `Φ₁` around the same
  map `f` which at every time carries the nonzero vectors off `f(B)`. Then `Φ₀` and `Φ₁` have the
  same tubular extension (`TauCeti.tubeExtension_eq_of_homotopy`) and the same Gysin map
  (`TauCeti.tubeGysinMap_eq_of_homotopy`). The hypothesis on `H` holds as soon as every `H_t` is
  injective and restricts to `f` on the zero section, as for an isotopy of tubes relative to the
  core (`TauCeti.tubeExtension_eq_of_homotopy_of_injective`,
  `TauCeti.tubeGysinMap_eq_of_homotopy_of_injective`); the intermediate maps need not be open
  embeddings. Indeed `H` is then a homotopy of maps of pairs `(E, E₀) ⟶ (X, X ∖ f(B))`, so the
  excision isomorphisms `Hⁿ(X, X ∖ f(B)) ≅ Hⁿ(E, E₀)` of the two tubes agree.
* **Base change.** Let `Φ' : E' → Y` be a tube around `f' : B' → Y`, and let `g : Y → X` and
  `ĝ : E' → E` be continuous maps with `Φ ∘ ĝ = g ∘ Φ'`, such that `g` carries `Y ∖ f'(B')` into
  `X ∖ f(B)`, that is `g⁻¹(f(B)) ⊆ f'(B')`. Then `ĝ` carries `E'₀` into `E₀`
  (`TauCeti.mapsTo_zeroSectionCompl_of_comp_eq`), so it is a map of Thom pairs, and pulling back
  commutes with the tubular extensions:

  `g^* ext_Φ(u) = ext_Φ'(ĝ^* u)`  (`TauCeti.tubeExtension_comp_singularCohomologyMap_of_comp_eq`).

  If moreover `ĝ` covers a map `g' : B' → B` of the bases, the Gysin maps satisfy

  `g^* i_!(a) = i'_!(g'^* a)`, where `i'_!` is the Gysin map of the pulled-back class `ĝ^* u`
  (`TauCeti.singularCohomologyMap_tubeGysinMap_of_comp_eq`).

  This is the form in which tubes enter the transverse base change formula of Gysin maps: for a
  smooth map `g` transverse to a submanifold `f(B)`, the preimage `B' = g⁻¹(f(B))` is a
  submanifold whose normal bundle is the pullback of that of `f(B)`, and a tube around `B'` chosen
  over the given tube gives the commuting square above. Constructing such a tube is not done
  here. Taking `g` the identity of `X`, a tube
  reparametrized by a map of total spaces has the tubular extension of the pulled-back class
  (`TauCeti.tubeExtension_eq_of_comp_eq`); for a fibrewise isomorphism over the identity of `B`
  that preserves the Thom class `u` the tubular extension of `u` does not change.
* **Rescaling.** A tube and its rescaling `v ↦ Φ(c(v) v)` by a positive continuous function `c`,
  if again a tube, are joined by the homotopy rescaling by `(1 - t) + t c`. So they have the same
  tubular extension and Gysin map (`TauCeti.tubeExtension_eq_of_eq_smul`,
  `TauCeti.tubeGysinMap_eq_of_eq_smul`): shrinking a tube into a smaller neighbourhood of its core
  changes nothing.

## Main results

* `TauCeti.tubeExtension_eq_of_homotopy`, `TauCeti.tubeGysinMap_eq_of_homotopy`: homotopic tubes,
  through maps carrying the nonzero vectors off the core, have the same tubular extension and the
  same Gysin map.
* `TauCeti.tubeExtension_eq_of_homotopy_of_injective`,
  `TauCeti.tubeGysinMap_eq_of_homotopy_of_injective`: the same for a homotopy through injective
  maps restricting to the core on the zero section.
* `TauCeti.tubeExtension_eq_of_eq_smul`, `TauCeti.tubeGysinMap_eq_of_eq_smul`: rescaling a tube
  fibrewise by a positive function changes neither.
* `TauCeti.tubeExtension_comp_singularCohomologyMap_of_comp_eq`: base change of the tubular
  extension along a commuting square of tubes.
* `TauCeti.singularCohomologyMap_tubeGysinMap_of_comp_eq`: base change of the Gysin map.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a normal bundle and the tubular extension).
* D. Quillen, *Elementary proofs of some results of cobordism theory using Steenrod operations*,
  Adv. Math. 7 (1971), 29–56, §1 (the Gysin homomorphism of a proper oriented map and its
  compatibility with transverse pullbacks).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

section Pair

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w} [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type w} [TopologicalSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}
  {B' : Type w} [TopologicalSpace B'] {F' : Type*} {E' : B' → Type w} [∀ b, Zero (E' b)]
  [TopologicalSpace (TotalSpace F' E')] {Y : Type w} [TopologicalSpace Y] {f' : C(B', Y)}
  {Φ' : C(TotalSpace F' E', Y)} {g : C(Y, X)} {ĝ : C(TotalSpace F' E', TotalSpace F E)}

/-- **A map over a tube preserves the nonzero vectors.** Let `Φ` and `Φ'` restrict to `f` and `f'`
on the zero sections, with `Φ'` injective, and let `Φ ∘ ĝ = g ∘ Φ'` for a map `g` carrying
`Y ∖ f'(B')` into `X ∖ f(B)`. Then `ĝ` carries the nonzero vectors of `E'` to nonzero vectors of
`E`. -/
theorem mapsTo_zeroSectionCompl_of_comp_eq (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
    (hΦ' : Function.Injective Φ') (hΦ'f' : ∀ b, Φ' (zeroSection F' E' b) = f' b)
    (hg : MapsTo g (range f')ᶜ (range f)ᶜ) (hΦĝ : Φ.comp ĝ = g.comp Φ') :
    MapsTo ĝ (zeroSectionCompl F' E') (zeroSectionCompl F E) := by
  intro v hv
  have hv' : g (Φ' v) ∉ range f := hg (mapsTo_zeroSectionCompl_compl_range hΦ' hΦ'f' hv)
  rw [← ContinuousMap.comp_apply g Φ', ← hΦĝ, ContinuousMap.comp_apply] at hv'
  generalize ĝ v = w at hv'
  obtain ⟨b, x⟩ := w
  rw [mem_zeroSectionCompl]
  rintro (hx : x = 0)
  subst hx
  exact hv' ⟨b, (hΦf b).symm⟩

/-- A homotopy through injective maps restricting to `f` on the zero section carries, at every
time, the nonzero vectors off `f(B)`. -/
private theorem homotopy_apply_notMem_range {Φ₀ Φ₁ : C(TotalSpace F E, X)} (H : Φ₀.Homotopy Φ₁)
    (hH : ∀ t, Function.Injective (H.curry t)) (hHf : ∀ t b, H (t, zeroSection F E b) = f b)
    (t : unitInterval) {v : TotalSpace F E} (hv : v ∈ zeroSectionCompl F E) :
    H (t, v) ∉ range f := by
  rw [← ContinuousMap.Homotopy.curry_apply]
  exact mapsTo_zeroSectionCompl_compl_range (hH t)
    (fun b ↦ (H.curry_apply t _).trans (hHf t b)) hv

end Pair

section Coefficients

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

section Homotopy

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w} [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type w} [TopologicalSpace X] {f : C(B, X)}
  {Φ₀ Φ₁ : C(TotalSpace F E, X)}

/-- **Homotopic tubes have the same tubular extension.** Let `Φ₀` and `Φ₁` be tubes around the
same map `f`, and let `H` be a homotopy from `Φ₀` to `Φ₁` carrying, at every time, the nonzero
vectors off `f(B)`. Then the tubular extensions `Hⁿ(E, E₀) ⟶ Hⁿ(X)` of `Φ₀` and `Φ₁` agree. -/
theorem tubeExtension_eq_of_homotopy (hΦ₀ : IsOpenEmbedding Φ₀)
    (hΦ₀f : ∀ b, Φ₀ (zeroSection F E b) = f b) (hΦ₁ : IsOpenEmbedding Φ₁)
    (hΦ₁f : ∀ b, Φ₁ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (H : Φ₀.Homotopy Φ₁)
    (hH : ∀ t v, v ∈ zeroSectionCompl F E → H (t, v) ∉ range f) (n : ℕ) :
    tubeExtension R k M F E hΦ₀ hΦ₀f hf n = tubeExtension R k M F E hΦ₁ hΦ₁f hf n := by
  have h : tubeCohomologyIso R k M F E hΦ₀ hΦ₀f hf n = tubeCohomologyIso R k M F E hΦ₁ hΦ₁f hf n :=
    Iso.ext (by
      rw [tubeCohomologyIso_hom, tubeCohomologyIso_hom, tubePairMap_eq_ofSubsetMap,
        tubePairMap_eq_ofSubsetMap]
      exact (TopPair.ofSubsetHomotopy (X := TopCat.of (TotalSpace F E)) (Y := TopCat.of X)
        (B := zeroSectionCompl F E) (B' := (range f)ᶜ) (g₀ := TopCat.ofHom Φ₀)
        (g₁ := TopCat.ofHom Φ₁) H hH).congr_singularCohomologyMap R k M n)
  rw [tubeExtension_def, tubeExtension_def, h]

/-- **Isotopic tubes have the same tubular extension.** Let `Φ₀` and `Φ₁` be tubes around the
same map `f`, joined by a homotopy `H` through injective maps that restrict to `f` on the zero
section. Then the tubular extensions of `Φ₀` and `Φ₁` agree. The intermediate maps need not be
open embeddings. -/
theorem tubeExtension_eq_of_homotopy_of_injective (hΦ₀ : IsOpenEmbedding Φ₀)
    (hΦ₀f : ∀ b, Φ₀ (zeroSection F E b) = f b) (hΦ₁ : IsOpenEmbedding Φ₁)
    (hΦ₁f : ∀ b, Φ₁ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (H : Φ₀.Homotopy Φ₁)
    (hH : ∀ t, Function.Injective (H.curry t)) (hHf : ∀ t b, H (t, zeroSection F E b) = f b)
    (n : ℕ) :
    tubeExtension R k M F E hΦ₀ hΦ₀f hf n = tubeExtension R k M F E hΦ₁ hΦ₁f hf n :=
  tubeExtension_eq_of_homotopy R k M hΦ₀ hΦ₀f hΦ₁ hΦ₁f hf H
    (fun t _ ↦ homotopy_apply_notMem_range H hH hHf t) n

end Homotopy

section Rescaling

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ Φ' : C(TotalSpace F E, X)}

variable (F E) in
/-- The fibrewise rescaling of a map of the total space by `(1 - t) + t c`, for `t ∈ [0, 1]`: a
homotopy from `Φ` to `Φ' = Φ ∘ (c • ·)`. -/
private def smulHomotopy (c : C(TotalSpace F E, ℝ))
    (hΦ' : ∀ v, Φ' v = Φ (TotalSpace.mk' F v.proj (c v • v.snd))) : Φ.Homotopy Φ' where
  toFun p := Φ (TotalSpace.mk' F p.2.proj (((1 - (p.1 : ℝ)) + p.1 * c p.2) • p.2.snd))
  continuous_toFun := Φ.continuous.comp
    (Continuous.smul_totalSpace (by fun_prop) continuous_snd)
  map_zero_left v := by simp
  map_one_left v := by simp [hΦ']

/-- **Rescaling a tube does not change its tubular extension.** Let `Φ` be a tube around `f` and
`c` a positive continuous function on the total space, such that `Φ' = Φ ∘ (c • ·)`, the tube
`Φ` with every vector `v` rescaled by `c v`, is again a tube around `f`. Then `Φ` and `Φ'` have the
same tubular extension: they are joined by the homotopy rescaling by `(1 - t) + t c`, through
maps carrying the nonzero vectors off `f(B)`. For instance, shrinking a tube radially into any
neighbourhood of the core does not change its tubular extension. -/
theorem tubeExtension_eq_of_eq_smul (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hΦ' : IsOpenEmbedding Φ')
    (hΦ'f : ∀ b, Φ' (zeroSection F E b) = f b) (hf : IsClosed (range f))
    (c : C(TotalSpace F E, ℝ)) (hc : ∀ v, 0 < c v)
    (hΦΦ' : ∀ v, Φ' v = Φ (TotalSpace.mk' F v.proj (c v • v.snd))) (n : ℕ) :
    tubeExtension R k M F E hΦ hΦf hf n = tubeExtension R k M F E hΦ' hΦ'f hf n := by
  refine tubeExtension_eq_of_homotopy R k M hΦ hΦf hΦ' hΦ'f hf (smulHomotopy F E c hΦΦ')
    (fun t v hv ↦ mapsTo_zeroSectionCompl_compl_range hΦ.injective hΦf ?_) n
  have ht₀ := unitInterval.nonneg t
  have ht₁ := unitInterval.le_one t
  have hs : (1 - (t : ℝ)) + t * c v ≠ 0 := by
    rcases ht₁.lt_or_eq with h | h
    · nlinarith [mul_nonneg ht₀ (hc v).le]
    · rw [h, sub_self, zero_add, one_mul]
      exact (hc v).ne'
  exact mem_zeroSectionCompl.2 (smul_ne_zero hs (mem_zeroSectionCompl.1 hv))

end Rescaling

section BaseChange

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w} [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type w} [TopologicalSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)}
  {B' : Type w} [TopologicalSpace B'] {F' : Type*} {E' : B' → Type w} [∀ b, Zero (E' b)]
  [TopologicalSpace (TotalSpace F' E')] {Y : Type w} [TopologicalSpace Y] {f' : C(B', Y)}
  {Φ' : C(TotalSpace F' E', Y)} {g : C(Y, X)} {ĝ : C(TotalSpace F' E', TotalSpace F E)}

/-- **Base change of the tubular extension.** Let `Φ` be a tube around `f` and `Φ'` a tube around
`f'`, and let `Φ ∘ ĝ = g ∘ Φ'` for maps `g : Y → X` and `ĝ : E' → E` such that `g` carries
`Y ∖ f'(B')` into `X ∖ f(B)`. Then `g^* ext_Φ(u) = ext_Φ'(ĝ^* u)`, where `ĝ` is a map of Thom
pairs by `TauCeti.mapsTo_zeroSectionCompl_of_comp_eq`. -/
@[reassoc]
theorem tubeExtension_comp_singularCohomologyMap_of_comp_eq (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (hΦ' : IsOpenEmbedding Φ')
    (hΦ'f' : ∀ b, Φ' (zeroSection F' E' b) = f' b) (hf' : IsClosed (range f'))
    (hg : MapsTo g (range f')ᶜ (range f)ᶜ) (hΦĝ : Φ.comp ĝ = g.comp Φ') (n : ℕ) :
    tubeExtension R k M F E hΦ hΦf hf n ≫ TopCat.singularCohomologyMap (TopCat.ofHom g) n =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ĝ)
          (mapsTo_zeroSectionCompl_of_comp_eq hΦf hΦ'.injective hΦ'f' hg hΦĝ)) n ≫
        tubeExtension R k M F' E' hΦ' hΦ'f' hf' n := by
  -- The map of pairs `(Y, Y ∖ f'(B')) ⟶ (X, X ∖ f(B))` induced by `g`.
  let gp := TopPair.ofSubsetMap (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom g) hg
  have hπ := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M) gp n
  rw [TopPair.ofSubsetMap_fst] at hπ
  -- The square of tubes is a commuting square of maps of pairs.
  have hsq : tubePairMap F' E' Φ' hΦ'.injective hΦ'f' ≫ gp =
      TopPair.ofSubsetMap (TopCat.ofHom ĝ)
          (mapsTo_zeroSectionCompl_of_comp_eq hΦf hΦ'.injective hΦ'f' hg hΦĝ) ≫
        tubePairMap F E Φ hΦ.injective hΦf :=
    by
      rw [tubePairMap_eq_ofSubsetMap, tubePairMap_eq_ofSubsetMap]
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
        (TopCat.ext fun v ↦ (DFunLike.congr_fun hΦĝ v).symm)
  have hiso : TopPair.singularCohomologyMap gp n ≫
        (tubeCohomologyIso R k M F' E' hΦ' hΦ'f' hf' n).hom =
      (tubeCohomologyIso R k M F E hΦ hΦf hf n).hom ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ĝ)
          (mapsTo_zeroSectionCompl_of_comp_eq hΦf hΦ'.injective hΦ'f' hg hΦĝ)) n := by
    rw [tubeCohomologyIso_hom, tubeCohomologyIso_hom, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, hsq]
  have hinv : (tubeCohomologyIso R k M F E hΦ hΦf hf n).inv ≫ TopPair.singularCohomologyMap gp n =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ĝ)
          (mapsTo_zeroSectionCompl_of_comp_eq hΦf hΦ'.injective hΦ'f' hg hΦĝ)) n ≫
        (tubeCohomologyIso R k M F' E' hΦ' hΦ'f' hf' n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hiso
  rw [tubeExtension_def, tubeExtension_def]
  -- Term mode: the cohomology of `TopCat.of X` is that of the ambient space of `(X, X ∖ f(B))`
  -- only after unfolding, so `rw [Category.assoc]` cannot match.
  exact (Category.assoc _ _ _).trans ((congrArg _ hπ).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hinv).trans (Category.assoc _ _ _))))

/-- **Base change of the tubular extension**, applied to a relative class:
`g^* ext_Φ(u) = ext_Φ'(ĝ^* u)`. -/
theorem singularCohomologyMap_tubeExtension_of_comp_eq (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (hΦ' : IsOpenEmbedding Φ')
    (hΦ'f' : ∀ b, Φ' (zeroSection F' E' b) = f' b) (hf' : IsClosed (range f'))
    (hg : MapsTo g (range f')ᶜ (range f)ᶜ) (hΦĝ : Φ.comp ĝ = g.comp Φ') {n : ℕ}
    (u : (thomPair F E).singularCohomology R k M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) n (tubeExtension R k M F E hΦ hΦf hf n u) =
      tubeExtension R k M F' E' hΦ' hΦ'f' hf' n
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ĝ)
          (mapsTo_zeroSectionCompl_of_comp_eq hΦf hΦ'.injective hΦ'f' hg hΦĝ)) n u) := by
  -- Term mode, as in `TauCeti.tubeExtension_singularCohomologyMap_tubePairMap`.
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans ((congrArg (fun φ ↦ φ u)
    (tubeExtension_comp_singularCohomologyMap_of_comp_eq R k M hΦ hΦf hf hΦ' hΦ'f' hf' hg hΦĝ
      n)).trans (ConcreteCategory.comp_apply _ _ _))

/-- **Reparametrizing a tube.** Let `Φ` be a tube around `f` and `Φ' = Φ ∘ ĝ` a tube around `f'`,
for a map of total spaces `ĝ : E' → E`, with `f(B) ⊆ f'(B')`. Then the tubular extension of `u`
through `Φ` is that of `ĝ^* u` through `Φ'`. For a fibrewise isomorphism `ĝ` over the identity
which preserves the Thom class `u`, the two tubes have the same tubular extension of `u`. -/
theorem tubeExtension_eq_of_comp_eq {Φ' : C(TotalSpace F' E', X)} {f' : C(B', X)}
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f))
    (hΦ' : IsOpenEmbedding Φ') (hΦ'f' : ∀ b, Φ' (zeroSection F' E' b) = f' b)
    (hf' : IsClosed (range f')) (hff' : range f ⊆ range f') (hΦĝ : Φ.comp ĝ = Φ') {n : ℕ}
    (u : (thomPair F E).singularCohomology R k M n) :
    tubeExtension R k M F E hΦ hΦf hf n u =
      tubeExtension R k M F' E' hΦ' hΦ'f' hf' n
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ĝ)
          (mapsTo_zeroSectionCompl_of_comp_eq (g := ContinuousMap.id X) hΦf hΦ'.injective hΦ'f'
            (fun _ hy hx ↦ hy (hff' hx)) (hΦĝ.trans (ContinuousMap.id_comp _).symm))) n u) := by
  rw [← singularCohomologyMap_tubeExtension_of_comp_eq R k M hΦ hΦf hf hΦ' hΦ'f' hf'
    (g := ContinuousMap.id X) (fun _ hy hx ↦ hy (hff' hx))
    (hΦĝ.trans (ContinuousMap.id_comp _).symm) u, TopCat.ofHom_id,
    TopCat.singularCohomologyMap_id, CategoryTheory.id_apply]

end BaseChange

end Coefficients

section Gysin

variable {B : Type w} [TopologicalSpace B] {F : Type*} [TopologicalSpace F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] {X : Type w} [TopologicalSpace X] {f : C(B, X)}
  {K : Type w} [CommRing K] {M : ModuleCat.{w} K}

section Homotopy

variable {Φ₀ Φ₁ : C(TotalSpace F E, X)}

/-- **Homotopic tubes have the same Gysin map.** Let `Φ₀` and `Φ₁` be tubes around the same map
`f`, and let `H` be a homotopy from `Φ₀` to `Φ₁` carrying, at every time, the nonzero vectors off
`f(B)`. Then the Gysin maps `Hᵖ(B; M) ⟶ Hᵐ(X; M)` of `Φ₀` and `Φ₁` agree. -/
theorem tubeGysinMap_eq_of_homotopy (hΦ₀ : IsOpenEmbedding Φ₀)
    (hΦ₀f : ∀ b, Φ₀ (zeroSection F E b) = f b) (hΦ₁ : IsOpenEmbedding Φ₁)
    (hΦ₁f : ∀ b, Φ₁ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (H : Φ₀.Homotopy Φ₁)
    (hH : ∀ t v, v ∈ zeroSectionCompl F E → H (t, v) ∉ range f) (n p m : ℕ) (h : p + n = m) :
    tubeGysinMap F E M hΦ₀ hΦ₀f hf n p m h = tubeGysinMap F E M hΦ₁ hΦ₁f hf n p m h := by
  ext u a
  rw [tubeGysinMap_apply, tubeGysinMap_apply,
    tubeExtension_eq_of_homotopy _ _ _ hΦ₀ hΦ₀f hΦ₁ hΦ₁f hf H hH]

/-- **Isotopic tubes have the same Gysin map.** Let `Φ₀` and `Φ₁` be tubes around the same map
`f`, joined by a homotopy `H` through injective maps that restrict to `f` on the zero section.
Then the Gysin maps of `Φ₀` and `Φ₁` agree. -/
theorem tubeGysinMap_eq_of_homotopy_of_injective (hΦ₀ : IsOpenEmbedding Φ₀)
    (hΦ₀f : ∀ b, Φ₀ (zeroSection F E b) = f b) (hΦ₁ : IsOpenEmbedding Φ₁)
    (hΦ₁f : ∀ b, Φ₁ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (H : Φ₀.Homotopy Φ₁)
    (hH : ∀ t, Function.Injective (H.curry t)) (hHf : ∀ t b, H (t, zeroSection F E b) = f b)
    (n p m : ℕ) (h : p + n = m) :
    tubeGysinMap F E M hΦ₀ hΦ₀f hf n p m h = tubeGysinMap F E M hΦ₁ hΦ₁f hf n p m h :=
  tubeGysinMap_eq_of_homotopy hΦ₀ hΦ₀f hΦ₁ hΦ₁f hf H
    (fun t _ ↦ homotopy_apply_notMem_range H hH hHf t) n p m h

end Homotopy

section BaseChange

variable {Φ : C(TotalSpace F E, X)}
  {B' : Type w} [TopologicalSpace B'] {F' : Type*} [TopologicalSpace F'] {E' : B' → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, Zero (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F' E'] {Y : Type w} [TopologicalSpace Y] {f' : C(B', Y)}
  {Φ' : C(TotalSpace F' E', Y)} {g : C(Y, X)} {ĝ : C(TotalSpace F' E', TotalSpace F E)}

/-- **Base change of the Gysin map.** Let `Φ` be a tube around `f` and `Φ'` a tube around `f'`,
and let `Φ ∘ ĝ = g ∘ Φ'` for maps `g : Y → X` and `ĝ : E' → E` such that `g` carries
`Y ∖ f'(B')` into `X ∖ f(B)` and `ĝ` covers a map `g' : B' → B` of the bases. Then
`g^* i_!(a) = i'_!(g'^* a)`, where `i_!` is the Gysin map of `u` through `Φ` and `i'_!` that of
`ĝ^* u` through `Φ'`. -/
theorem singularCohomologyMap_tubeGysinMap_of_comp_eq (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (hΦ' : IsOpenEmbedding Φ')
    (hΦ'f' : ∀ b, Φ' (zeroSection F' E' b) = f' b) (hf' : IsClosed (range f'))
    (hg : MapsTo g (range f')ᶜ (range f)ᶜ) (hΦĝ : Φ.comp ĝ = g.comp Φ') (g' : C(B', B))
    (hĝ : ∀ v, (ĝ v).proj = g' v.proj) {n p m : ℕ} (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) m (tubeGysinMap F E M hΦ hΦf hf n p m h u a) =
      tubeGysinMap F' E' M hΦ' hΦ'f' hf' n p m h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ĝ)
          (mapsTo_zeroSectionCompl_of_comp_eq hΦf hΦ'.injective hΦ'f' hg hΦĝ)) n u)
        (TopCat.singularCohomologyMap (TopCat.ofHom g') p a) := by
  have hcov : TopPair.Hom.fst (TopPair.ofSubsetMap (X := TopCat.of (TotalSpace F' E'))
      (Y := TopCat.of (TotalSpace F E)) (TopCat.ofHom ĝ)
        (mapsTo_zeroSectionCompl_of_comp_eq hΦf hΦ'.injective hΦ'f' hg hΦĝ)) ≫
          thomPairProj F E = thomPairProj F' E' ≫ TopCat.ofHom g' := by
    rw [TopPair.ofSubsetMap_fst]
    exact TopCat.ext fun v ↦ (thomPairProj_apply F E (ĝ v)).trans
      ((hĝ v).trans (congrArg g' (thomPairProj_apply F' E' v).symm))
  rw [tubeGysinMap_apply, tubeGysinMap_apply, thomMap_naturality F E _ _ hcov,
    singularCohomologyMap_tubeExtension_of_comp_eq _ _ _ hΦ hΦf hf hΦ' hΦ'f' hf' hg hΦĝ]

end BaseChange

end Gysin

section GysinRescaling

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ Φ' : C(TotalSpace F E, X)}
  {K : Type w} [CommRing K] {M : ModuleCat.{w} K}

/-- **Rescaling a tube does not change its Gysin map.** If `Φ' = Φ ∘ (c • ·)` is the tube `Φ` with
every vector `v` rescaled by `c v > 0`, then `Φ` and `Φ'` have the same Gysin map. -/
theorem tubeGysinMap_eq_of_eq_smul (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hΦ' : IsOpenEmbedding Φ')
    (hΦ'f : ∀ b, Φ' (zeroSection F E b) = f b) (hf : IsClosed (range f))
    (c : C(TotalSpace F E, ℝ)) (hc : ∀ v, 0 < c v)
    (hΦΦ' : ∀ v, Φ' v = Φ (TotalSpace.mk' F v.proj (c v • v.snd))) (n p m : ℕ) (h : p + n = m) :
    tubeGysinMap F E M hΦ hΦf hf n p m h = tubeGysinMap F E M hΦ' hΦ'f hf n p m h := by
  ext u a
  rw [tubeGysinMap_apply, tubeGysinMap_apply,
    tubeExtension_eq_of_eq_smul _ _ _ hΦ hΦf hΦ' hΦ'f hf c hc hΦΦ']

end GysinRescaling

end TauCeti
