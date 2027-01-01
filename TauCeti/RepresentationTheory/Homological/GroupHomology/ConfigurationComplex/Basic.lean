/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.Algebra.Homology.ChainComplex.Exact
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.RepresentationTheory.Augmentation.Basic
import Mathlib.SetTheory.Cardinal.Embedding
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.Homology.Augment
import TauCeti.RepresentationTheory.OfMulAction.Coinvariants
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# The complex of ordered configurations

For a type `X`, the complex of ordered configurations `C_*(X)` has in degree `n` the free
`k`-module on the injective words `Fin (n + 1) ↪ X`, the ordered tuples of `n + 1` pairwise
distinct points of `X`. Its differential is the alternating sum of the faces deleting one entry,
`[x] ↦ ∑ᵢ (-1)ⁱ [x ∘ Fin.succAbove i]`. A group `G` acting on `X` acts on the words entrywise, so
`C_*(X)` is a chain complex of permutation representations of `G`
(`TauCeti.configurationComplex k G X`). An injection `X → Y` which is equivariant along a group
homomorphism `φ : G →* H` induces a chain map from `C_*(X)` to `C_*(Y)` with its action restricted
to `G` along `φ` (`TauCeti.configurationComplex.map`); for an injection equivariant for one group,
take `φ` to be the identity.

The augmentation `C_0(X) ⟶ k` sends every point to `1`. The augmented complex
`TauCeti.augmentedConfigurationComplex k G X` has `k` in degree `0` and `C_(n - 1)(X)` in
degree `n ≥ 1`; by a theorem of Farmer (Kerz, Theorem 1) it is exact in every degree `n < |X|`
(`TauCeti.augmentedConfigurationComplex_exactAt`). For infinite `X` it is acyclic, so the
augmentation is a quasi-isomorphism from `C_*(X)` to `k` placed in degree `0`.

The terms `k[Fin n ↪ X]` for all `n`, with the alternating sums of faces
(`TauCeti.configurationDifferential`), form the augmented complex up to the identification of
`k[Fin 0 ↪ X]` with `k`, and the exactness is proved there
(`TauCeti.exact_configurationDifferential`), by inserting letters. Prepending a point `x` to the
words avoiding `x`, and sending the other words to `0`, is a homotopy from the identity to an
operator which kills the words avoiding `x` and keeps the set of letters of every other word.
Applying these operators for `n + 2` distinct points to a cycle of words of length `n + 1`
changes it by a boundary and kills it, since no such word has `n + 2` distinct letters. Weibel's
proof for infinite `X` prepends instead a single point avoiding every word of the cycle.

## Main definitions

* `TauCeti.configurationFace G X i`: the face deleting the `i`-th entry of an injective word.
* `TauCeti.configurationDifferential k G X n`: the alternating sum of the faces
  `k[Fin (n + 1) ↪ X] ⟶ k[Fin n ↪ X]`.
* `TauCeti.configurationComplex k G X`: the complex of ordered configurations.
* `TauCeti.configurationMap k n f hf`: the map `k[Fin n ↪ X] ⟶ k[Fin n ↪ Y]` induced by an
  injection `f : X → Y` equivariant along `φ : G →* H`, with the action on the target restricted
  along `φ`.
* `TauCeti.configurationComplex.map k f hf`: the chain map induced by such an injection.
* `TauCeti.augmentedConfigurationComplex k G X`: the complex augmented by
  `TauCeti.permutationAugmentation`.
* `TauCeti.configurationComplex.εToSingle₀ k G X`: the augmentation as a chain map to `k` placed
  in degree `0`, as `Rep.standardComplex.εToSingle₀` for the standard complex.
* `TauCeti.configurationComplex.coinvariants k G X`: the complex `C_*(X)_G` of coinvariants. The
  class of a word in it is `TauCeti.configurationComplex.coinvariantsWord`, and
  `TauCeti.configurationComplex.coinvariantsDesc` is the linear map out of a term determined by an
  orbit-invariant function on the words.

## Main results

* `TauCeti.configurationDifferential_single`: the differential on an injective word.
* `TauCeti.exact_configurationDifferential`: the alternating sums of faces are exact at
  `k[Fin (n + 1) ↪ X]` when `n + 1 < |X|`.
* `TauCeti.exact_configurationDifferential_permutationAugmentation`: exactness at the points, with
  the augmentation `k[Fin 1 ↪ X] ⟶ k`, for every `X`.
* `TauCeti.isZero_configurationComplex_X`, `TauCeti.isZero_augmentedConfigurationComplex_X`: the
  term in degree `n` vanishes when `|X| < n + 1`, respectively `|X| < n`, since there are no
  injective words of that length.
* `TauCeti.augmentedConfigurationComplex_exactAt`: the augmented complex is exact in every degree
  `n < |X|`.
* `TauCeti.configurationComplex.quasiIso_εToSingle₀`: for infinite `X`, the augmentation is a
  quasi-isomorphism.
* `TauCeti.configurationComplex.map_id`, `TauCeti.configurationComplex.map_comp`: the induced
  chain maps respect identities and composites, the second map of a composite restricted along
  the first homomorphism.
* `TauCeti.configurationComplex.map_comp_εToSingle₀`: the induced chain maps commute with the
  augmentations.
* `TauCeti.configurationComplex.coinvariants_exactAt`: if `G` acts `(n + 1)`-transitively on `X`
  and `n ≠ 0`, the coinvariants `C_*(X)_G` are exact in degree `n`, except when `n` is odd and `X`
  has exactly `n + 1` points.
* `TauCeti.configurationComplex.coinvariantsHomologyZeroEquiv`: for nonempty `X`, the homology of
  `C_*(X)_G` in degree `0` is `k`.

## Implementation notes

The two complexes are not exposed. Their terms and differentials are given by the `@[simp]`
lemmas `TauCeti.configurationComplex_X`, `TauCeti.configurationComplex_d`,
`TauCeti.augmentedConfigurationComplex_X_zero`, `TauCeti.augmentedConfigurationComplex_X_succ`,
`TauCeti.augmentedConfigurationComplex_d_one_zero` and
`TauCeti.augmentedConfigurationComplex_d_succ_succ`, with `eqToHom` along the equalities of terms.
The maps along a group homomorphism `φ` take values in restrictions along `φ`, as
`MulActionHom.toRepRes` does.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.5.5, Lemma VI.5.5.1 and, for the coinvariants,
  Lemma VI.5.6.
* M. Kerz, *The complex of words and Nakaoka stability*, Homology Homotopy Appl. 7 (2005),
  77–85, Theorem 1; arXiv:math/0410261.
* F. D. Farmer, *Cellular homology for posets*, Math. Japon. 23 (1978/79), 607–613.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra

namespace TauCeti

universe u v w

section Complex

variable (k : Type u) [Ring k] (G : Type v) [Group G] (X : Type w) [MulAction G X]

/-- The face deleting the `i`-th entry of an injective word, `x ↦ x ∘ Fin.succAbove i`, as a map
of `G`-sets. -/
def configurationFace {n : ℕ} (i : Fin (n + 1)) : (Fin (n + 1) ↪ X) →[G] (Fin n ↪ X) where
  toFun x := (Fin.succAboveEmb i).trans x
  map_smul' _ _ := rfl

variable {G X}

/-- The entries of a face of a word. -/
@[simp]
theorem configurationFace_apply {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) ↪ X) (j : Fin n) :
    configurationFace G X i x j = x (i.succAbove j) :=
  (rfl)

/-- The letters of a face of a word are letters of the word. -/
theorem range_configurationFace_subset {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) ↪ X) :
    Set.range (configurationFace G X i x) ⊆ Set.range x :=
  Set.range_comp_subset_range i.succAbove x

/-- The semi-simplicial identities: for `i ≤ j`, deleting the entry `j + 1` and then the entry
`i` is the same as deleting the entry `i` and then the entry `j`. -/
theorem configurationFace_configurationFace {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (x : Fin (n + 2) ↪ X) :
    configurationFace G X i (configurationFace G X j.succ x) =
      configurationFace G X j (configurationFace G X i.castSucc x) := by
  ext c
  have h := Fin.succAbove_succAbove_succAbove_predAbove j.succ i c
  rw [Fin.succAbove_succ_of_le _ _ hij, Fin.predAbove_succ_of_le _ _ hij] at h
  simp [h]

/-- Deleting the first entry of the word `a :: x` gives back `x`. -/
@[simp]
theorem configurationFace_zero_cons {n : ℕ} (x : Fin n ↪ X) {a : X} (ha : a ∉ Set.range x) :
    configurationFace G X 0 (Fin.Embedding.cons x ha) = x := by
  ext c
  simp

/-- Deleting the entry `i + 1` of the word `a :: x` gives the word `a :: y`, where `y` is `x`
with its entry `i` deleted. -/
@[simp]
theorem configurationFace_succ_cons {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) ↪ X) {a : X}
    (ha : a ∉ Set.range x) :
    configurationFace G X i.succ (Fin.Embedding.cons x ha) =
      Fin.Embedding.cons (configurationFace G X i x)
        fun h ↦ ha (range_configurationFace_subset i x h) := by
  ext c
  cases c using Fin.cases <;> simp

/-- Composing a word with an embedding commutes with deleting an entry, whatever group acts on
the target of the embedding. -/
theorem configurationFace_trans (H : Type*) [Group H] {Y : Type*} [MulAction H Y] {n : ℕ}
    (i : Fin (n + 1)) (x : Fin (n + 1) ↪ X) (e : X ↪ Y) :
    (configurationFace G X i x).trans e = configurationFace H Y i (x.trans e) := by
  ext c
  simp

variable (G X)

/-- The differential `k[Fin (n + 1) ↪ X] ⟶ k[Fin n ↪ X]` of the complex of ordered
configurations, the alternating sum of the faces: `[x] ↦ ∑ᵢ (-1)ⁱ [x ∘ Fin.succAbove i]`. -/
def configurationDifferential (n : ℕ) :
    Rep.ofMulAction k G (Fin (n + 1) ↪ X) ⟶ Rep.ofMulAction k G (Fin n ↪ X) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
    ((configurationFace G X i).toRepRes (φ := MonoidHom.id G) :
      Rep.ofMulAction k G (Fin (n + 1) ↪ X) ⟶ Rep.ofMulAction k G (Fin n ↪ X))

/-- The differential is the alternating sum of the maps of permutation representations induced by
the faces. -/
theorem configurationDifferential_def (n : ℕ) :
    configurationDifferential k G X n =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        ((configurationFace G X i).toRepRes (φ := MonoidHom.id G) :
          Rep.ofMulAction k G (Fin (n + 1) ↪ X) ⟶ Rep.ofMulAction k G (Fin n ↪ X)) :=
  (rfl)

variable {k G X}

-- `simp` reduces the carriers of the `abbrev` `Rep.ofMulAction` in implicit type arguments before
-- it looks a term up, so the left-hand sides of the `simp` lemmas evaluating morphisms on basis
-- vectors are stated through `dsimp% only`, as in #8315.
/-- The differential on an injective word: `[x] ↦ ∑ᵢ (-1)ⁱ [x ∘ Fin.succAbove i]`. -/
@[simp]
theorem configurationDifferential_single {n : ℕ} (x : Fin (n + 1) ↪ X) (r : k) :
    (dsimp% only ((configurationDifferential k G X n).hom (single x r))) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • single (configurationFace G X i x) r := by
  simp only [configurationDifferential, Rep.sum_hom, Rep.zsmul_hom, Pi.smul_apply,
    Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.coe_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (MulActionHom.toRepRes_hom_single _ _ _)

variable (k G X)

/-- The alternating sums of faces compose to zero. -/
@[reassoc (attr := simp)]
theorem configurationDifferential_comp_configurationDifferential (n : ℕ) :
    configurationDifferential k G X (n + 1) ≫ configurationDifferential k G X n = 0 := by
  refine Rep.ofMulAction_hom_ext fun x ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, configurationDifferential_single,
    map_sum, Rep.zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zsmul, configurationDifferential_single]).trans ?_
  exact sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ single (configurationFace G X j (configurationFace G X i x)) (1 : k))
    fun i j hij ↦ by rw [configurationFace_configurationFace hij]

/-- The complex of ordered configurations of `X`, a chain complex of `k`-linear representations
of `G`: its term in degree `n` is the permutation representation on the injective words
`Fin (n + 1) ↪ X`, and its differential is the alternating sum of the faces. -/
def configurationComplex : ChainComplex (Rep k G) ℕ :=
  ChainComplex.of (fun n ↦ Rep.ofMulAction k G (Fin (n + 1) ↪ X))
    (fun n ↦ configurationDifferential k G X (n + 1))
    fun n ↦ configurationDifferential_comp_configurationDifferential k G X (n + 1)

/-- The term in degree `n` is the permutation representation on the words of length `n + 1`. -/
@[simp]
theorem configurationComplex_X (n : ℕ) :
    (configurationComplex k G X).X n = Rep.ofMulAction k G (Fin (n + 1) ↪ X) :=
  (rfl)

/-- The differential out of degree `n + 1` is the alternating sum of the faces. -/
@[simp]
theorem configurationComplex_d (n : ℕ) :
    (configurationComplex k G X).d (n + 1) n =
      eqToHom (configurationComplex_X k G X (n + 1)) ≫ configurationDifferential k G X (n + 1) ≫
        eqToHom (configurationComplex_X k G X n).symm := by
  -- `configurationComplex` is `ChainComplex.of` of the permutation representations and the
  -- alternating sums of faces, so both `eqToHom`s are identities
  exact (ChainComplex.of_d (fun n ↦ Rep.ofMulAction k G (Fin (n + 1) ↪ X))
    (fun n ↦ configurationDifferential k G X (n + 1)) n).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The term in degree `n` vanishes when `X` has fewer than `n + 1` points, since there are no
injective words of length `n + 1`. -/
theorem isZero_configurationComplex_X {n : ℕ} (hn : ENat.card X < n + 1) :
    Limits.IsZero ((configurationComplex k G X).X n) := by
  have : IsEmpty (Fin (n + 1) ↪ X) :=
    ⟨fun e ↦ (ENat.card_le_card_of_injective e.injective).not_gt (by simpa using hn)⟩
  rw [configurationComplex_X]
  exact Rep.isZero_ofMulAction_of_isEmpty

variable {G X} {H : Type*} [Group H] {K : Type*} [Group K] {Y Z : Type w} [MulAction H Y]
  [MulAction K Z] {φ : G →* H} {ψ : H →* K}

/-- The map `k[Fin n ↪ X] ⟶ k[Fin n ↪ Y]` of permutation representations induced by an injection
`f : X → Y` equivariant along a group homomorphism `φ : G →* H`, sending a word `[x]` to
`[f ∘ x]`. The action of `H` on the target is restricted along `φ`. -/
def configurationMap (n : ℕ) (f : X →ₑ[φ] Y) (hf : Function.Injective f) :
    Rep.ofMulAction k G (Fin n ↪ X) ⟶ Rep.res φ (Rep.ofMulAction k H (Fin n ↪ Y)) :=
  MulActionHom.toRepRes
    { toFun x := x.trans ⟨f, hf⟩
      map_smul' g x := Function.Embedding.ext fun c ↦ map_smulₛₗ f g (x c) }

/-- The map induced by an equivariant injection `f` on a word: `[x] ↦ [f ∘ x]`. -/
@[simp]
theorem configurationMap_single {n : ℕ} (f : X →ₑ[φ] Y) (hf : Function.Injective f)
    (x : Fin n ↪ X) (r : k) :
    (dsimp% only ((configurationMap k n f hf).hom (single x r))) =
      single (x.trans ⟨f, hf⟩) r :=
  MulActionHom.toRepRes_hom_single _ _ _

/-- The identity induces the identity. -/
@[simp]
theorem configurationMap_id (n : ℕ) :
    configurationMap k n (φ := MonoidHom.id G) (MulActionHom.id G) Function.injective_id =
      𝟙 (Rep.ofMulAction k G (Fin n ↪ X)) :=
  Rep.ofMulAction_hom_ext fun x ↦ by
    rw [configurationMap_single, Rep.id_apply]
    exact congrArg (single · 1) (Function.Embedding.ext fun c ↦ by simp)

/-- A composite of equivariant injections induces the composite of the induced maps, the second
one restricted along the first homomorphism. -/
@[simp]
theorem configurationMap_comp (n : ℕ) (g : Y →ₑ[ψ] Z) (hg : Function.Injective g)
    (f : X →ₑ[φ] Y) (hf : Function.Injective f) :
    configurationMap k n (φ := ψ.comp φ) (g.comp f (κ := ⟨rfl⟩)) (hg.comp hf) =
      configurationMap k n f hf ≫ (Rep.resFunctor φ).map (configurationMap k n g hg) :=
  Rep.ofMulAction_hom_ext fun _ ↦ by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, configurationMap_single,
      configurationMap_single, Rep.resMap_hom_apply, configurationMap_single]
    exact congrArg (single · 1) (Function.Embedding.ext fun c ↦ by simp)

/-- The maps induced by an equivariant injection commute with the differentials. -/
@[reassoc]
theorem configurationMap_comp_configurationDifferential (n : ℕ) (f : X →ₑ[φ] Y)
    (hf : Function.Injective f) :
    configurationMap k (n + 1) f hf ≫ (Rep.resFunctor φ).map (configurationDifferential k H Y n) =
      configurationDifferential k G X n ≫ configurationMap k n f hf :=
  Rep.ofMulAction_hom_ext fun _ ↦ by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, configurationMap_single, Rep.resMap_hom_apply,
      configurationDifferential_single, configurationDifferential_single, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, configurationMap_single, configurationFace_trans H]

/-- An injection `f : X → Y` equivariant along a group homomorphism `φ : G →* H` induces a chain
map from the complex of ordered configurations of `X` to the restriction along `φ` of the
complex of `Y`, sending a word `[x]` to `[f ∘ x]`. -/
def configurationComplex.map (f : X →ₑ[φ] Y) (hf : Function.Injective f) :
    configurationComplex k G X ⟶
      ((Rep.resFunctor φ).mapHomologicalComplex _).obj (configurationComplex k H Y) where
  f n := eqToHom (configurationComplex_X k G X n) ≫ configurationMap k (n + 1) f hf ≫
    eqToHom (congrArg (Rep.res φ) (configurationComplex_X k H Y n).symm)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    simp [configurationMap_comp_configurationDifferential_assoc]

/-- In degree `n`, the chain map induced by an equivariant injection is the map of the words of
length `n + 1`. -/
@[simp]
theorem configurationComplex.map_f (f : X →ₑ[φ] Y) (hf : Function.Injective f) (n : ℕ) :
    (configurationComplex.map k f hf).f n =
      eqToHom (configurationComplex_X k G X n) ≫ configurationMap k (n + 1) f hf ≫
        eqToHom (congrArg (Rep.res φ) (configurationComplex_X k H Y n).symm) :=
  (rfl)

/-- The identity induces the identity chain map. -/
@[simp]
theorem configurationComplex.map_id :
    configurationComplex.map k (φ := MonoidHom.id G) (MulActionHom.id G) Function.injective_id =
      𝟙 (configurationComplex k G X) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ by simp

/-- The chain map induced by a composite of equivariant injections is the composite of the
induced chain maps, the second one restricted along the first homomorphism. -/
@[simp]
theorem configurationComplex.map_comp (g : Y →ₑ[ψ] Z) (hg : Function.Injective g)
    (f : X →ₑ[φ] Y) (hf : Function.Injective f) :
    configurationComplex.map k (φ := ψ.comp φ) (g.comp f (κ := ⟨rfl⟩)) (hg.comp hf) =
      configurationComplex.map k f hf ≫
        ((Rep.resFunctor φ).mapHomologicalComplex _).map (configurationComplex.map k g hg) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ by
    simp only [configurationComplex.map_f, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, Rep.resMap_comp, Rep.resMap_eqToHom]
    rw [configurationMap_comp k (n + 1) g hg f hf]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Complex

section Exactness

variable {k : Type u} [Ring k] {G : Type v} [Group G] {X : Type w} [MulAction G X]

private theorem configurationDifferential_hom_configurationDifferential_hom {n : ℕ}
    (c : MonoidAlgebra k (Fin (n + 2) ↪ X)) :
    (configurationDifferential k G X n).hom ((configurationDifferential k G X (n + 1)).hom c) =
      0 := by
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    configurationDifferential_comp_configurationDifferential, Rep.zero_hom,
    Representation.IntertwiningMap.coe_zero, Pi.zero_apply]

variable (k) in
open scoped Classical in
/-- The cone on a point `x`: it prepends `x` to the injective words avoiding `x`, and sends the
other words to `0`. -/
private def cone (x : X) (n : ℕ) :
    MonoidAlgebra k (Fin n ↪ X) →ₗ[k] MonoidAlgebra k (Fin (n + 1) ↪ X) :=
  Finsupp.linearCombination k (fun w : Fin n ↪ X ↦
      if h : x ∈ Set.range w then 0 else single (Fin.Embedding.cons w h) 1) ∘ₗ
    (coeffLinearEquiv k).toLinearMap

private theorem cone_single_of_mem {x : X} {n : ℕ} {w : Fin n ↪ X} (h : x ∈ Set.range w)
    (r : k) : cone k x n (single w r) = 0 := by
  simp [cone, h]

private theorem cone_single_of_notMem {x : X} {n : ℕ} {w : Fin n ↪ X} (h : x ∉ Set.range w)
    (r : k) : cone k x n (single w r) = single (Fin.Embedding.cons w h) r := by
  simp [cone, h]

/-- For a word avoiding `x`, the cone on `x` contracts: `d (x :: w) + x :: d w = w`. -/
private theorem d_cone_add_cone_d_of_notMem {x : X} {n : ℕ} {w : Fin (n + 1) ↪ X}
    (hx : x ∉ Set.range w) :
    (configurationDifferential k G X (n + 1)).hom (cone k x (n + 1) (single w 1)) +
      cone k x n ((configurationDifferential k G X n).hom (single w 1)) = single w 1 := by
  have hx' (i : Fin (n + 1)) : x ∉ Set.range (configurationFace G X i w) :=
    fun h ↦ hx (range_configurationFace_subset i w h)
  rw [cone_single_of_notMem hx, configurationDifferential_single, Fin.sum_univ_succ,
    configurationDifferential_single, map_sum]
  simp only [configurationFace_zero_cons, configurationFace_succ_cons, map_zsmul,
    cone_single_of_notMem (hx' _), Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib]
  abel

/-- For a word whose entry `j` is `x`, `d (x :: w) + x :: d w = (-1)ʲ (x :: y)`, where `y` is `w`
with its entry `j` deleted. -/
private theorem d_cone_add_cone_d_of_apply_eq {x : X} {n : ℕ} {w : Fin (n + 1) ↪ X}
    {j : Fin (n + 1)} (hj : w j = x) :
    (configurationDifferential k G X (n + 1)).hom (cone k x (n + 1) (single w 1)) +
      cone k x n ((configurationDifferential k G X n).hom (single w 1)) =
      (-1 : ℤ) ^ (j : ℕ) • cone k x n (single (configurationFace G X j w) 1) := by
  rw [cone_single_of_mem ⟨j, hj⟩, map_zero, zero_add, configurationDifferential_single, map_sum]
  refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp) |>.trans (map_zsmul _ _ _)
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  rw [map_zsmul, cone_single_of_mem ⟨c, by rw [configurationFace_apply, hc, hj]⟩, smul_zero]

/-- The word `w`, minus `d (x :: w) + x :: d w`, is a combination of words having all the letters
of `w`, and `x` among them. -/
private theorem single_sub_d_cone_sub_cone_d_mem_supported {x : X} {s : Set X} {n : ℕ}
    {w : Fin (n + 1) ↪ X} (hw : s ⊆ Set.range w) :
    single w 1 - (configurationDifferential k G X (n + 1)).hom (cone k x (n + 1) (single w 1)) -
        cone k x n ((configurationDifferential k G X n).hom (single w 1)) ∈
      supported k k {w : Fin (n + 1) ↪ X | insert x s ⊆ Set.range w} := by
  rw [sub_sub, supported_eq_span_single]
  by_cases hx : x ∈ Set.range w
  · obtain ⟨j, hj⟩ := hx
    have hj' : x ∉ Set.range (configurationFace G X j w) := by
      rintro ⟨c, hc⟩
      rw [configurationFace_apply, ← hj] at hc
      exact Fin.succAbove_ne j c (w.injective hc)
    rw [d_cone_add_cone_d_of_apply_eq hj, cone_single_of_notMem hj']
    refine sub_mem (Submodule.subset_span ⟨w, Set.insert_subset ⟨j, hj⟩ hw, rfl⟩)
      (zsmul_mem (Submodule.subset_span ?_) _)
    refine ⟨_, ?_, rfl⟩
    rintro y (rfl | hy)
    · exact ⟨0, by simp⟩
    obtain ⟨c, rfl⟩ := hw hy
    rcases eq_or_ne c j with rfl | hc
    · exact ⟨0, by simp [hj]⟩
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
    exact ⟨c'.succ, by simp⟩
  · rw [d_cone_add_cone_d_of_notMem hx, sub_self]
    exact zero_mem _

/-- The operator `c ↦ c - d (x :: c) - x :: d c` sends the combinations of words having the
letters `s` to combinations of words having the letters `s` and `x`. -/
private theorem sub_d_cone_sub_cone_d_mem_supported {x : X} {s : Set X} {n : ℕ}
    {c : MonoidAlgebra k (Fin (n + 1) ↪ X)}
    (hc : c ∈ supported k k {w : Fin (n + 1) ↪ X | s ⊆ Set.range w}) :
    c - (configurationDifferential k G X (n + 1)).hom (cone k x (n + 1) c) -
        cone k x n ((configurationDifferential k G X n).hom c) ∈
      supported k k {w : Fin (n + 1) ↪ X | insert x s ⊆ Set.range w} := by
  rw [supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨w, hw, rfl⟩ := hc
    exact single_sub_d_cone_sub_cone_d_mem_supported hw
  | zero => simp
  | add a b _ _ ha hb =>
    convert add_mem ha hb using 1
    simp only [map_add]
    abel
  | smul r a _ ha =>
    convert Submodule.smul_mem _ r ha using 1
    simp only [map_smul, smul_sub]

/-- A cycle of words of length `n + 1` differs by a boundary from a cycle of combinations of
words containing every point of `s`. -/
private theorem exists_sub_mem_range_of_eq_zero {n : ℕ} (s : Finset X)
    {c : MonoidAlgebra k (Fin (n + 1) ↪ X)} (hc : (configurationDifferential k G X n).hom c = 0) :
    ∃ c' ∈ supported k k {w : Fin (n + 1) ↪ X | (s : Set X) ⊆ Set.range w},
      (configurationDifferential k G X n).hom c' = 0 ∧
        c - c' ∈ Set.range (configurationDifferential k G X (n + 1)).hom := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c, mem_supported'.2 fun w hw ↦ (hw (by simp)).elim, hc, 0, by simp⟩
  | insert x s _ ih =>
    obtain ⟨c', hc', hc'0, b, hb⟩ := ih
    refine ⟨c' - (configurationDifferential k G X (n + 1)).hom (cone k x (n + 1) c'), ?_,
      ?_, b + cone k x (n + 1) c', ?_⟩
    · have := sub_d_cone_sub_cone_d_mem_supported (G := G) (x := x) hc'
      rwa [hc'0, map_zero, sub_zero, ← Finset.coe_insert] at this
    · rw [map_sub, hc'0, configurationDifferential_hom_configurationDifferential_hom, sub_zero]
    · rw [map_add, hb]
      abel

variable (k G X) in
/-- **Exactness of the complex of ordered configurations** (Farmer; Kerz, Theorem 1). The
alternating sums of faces are exact at `k[Fin (n + 1) ↪ X]` when `n + 1 < |X|`, in particular for
every `n` when `X` is infinite. -/
theorem exact_configurationDifferential {n : ℕ} (hn : (n + 1 : ℕ∞) < ENat.card X) :
    Function.Exact (configurationDifferential k G X (n + 1)).hom
      (configurationDifferential k G X n).hom := by
  refine fun c ↦ ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s : Finset X, n + 1 < s.card := by
      rcases finite_or_infinite X with hX | hX
      · have := Fintype.ofFinite X
        refine ⟨Finset.univ, ?_⟩
        rw [ENat.card_eq_coe_fintype_card] at hn
        rw [Finset.card_univ]
        exact_mod_cast hn
      · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X (n + 2)
        exact ⟨s, by omega⟩
    obtain ⟨c', hc', -, hcc'⟩ := exists_sub_mem_range_of_eq_zero s hc
    -- no word of length `n + 1` has the `n + 2` distinct letters of `s`, so `c' = 0`
    have hc'0 : c' = 0 := MonoidAlgebra.ext <| Finsupp.ext fun w ↦ by
      rw [MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
      refine mem_supported'.1 hc' w fun hw ↦ ?_
      have := Finset.card_le_card (s := s) (t := Finset.univ.map w) fun y hy ↦ by
        simpa using hw hy
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
      omega
    rwa [hc'0, sub_zero] at hcc'
  · rintro ⟨b, rfl⟩
    exact configurationDifferential_hom_configurationDifferential_hom b

variable (k G X) in
/-- The complex of ordered configurations is exact in degree `n + 1` when `n + 2 < |X|`. -/
theorem configurationComplex_exactAt {n : ℕ} (hn : (n + 2 : ℕ∞) < ENat.card X) :
    (configurationComplex k G X).ExactAt (n + 1) := by
  rw [configurationComplex]
  exact ChainComplex.of_exactAt_succ _ _
    (fun n ↦ configurationDifferential_comp_configurationDifferential k G X (n + 1)) n <|
      (Rep.exact_iff_function_exact _).2 <|
        exact_configurationDifferential k G X (by exact_mod_cast hn)

end Exactness

section Augmentation

variable (k : Type u) [Ring k] (G : Type v) [Group G] (X : Type u) [MulAction G X]

/-- The augmentation `k[Fin 1 ↪ X] ⟶ k`, sending every point to `1`, vanishes on the boundaries
of the words of length `2`: `[(x₀, x₁)] ↦ [x₁] - [x₀] ↦ 0`. -/
@[reassoc (attr := simp)]
theorem configurationDifferential_comp_permutationAugmentation :
    configurationDifferential k G X 1 ≫ permutationAugmentation k G (Fin 1 ↪ X) = 0 := by
  refine Rep.ofMulAction_hom_ext fun x ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, configurationDifferential_single,
    permutationAugmentation_apply, map_sum]
  simp [Fin.sum_univ_two]

/-- The augmentation `C_0(X) ⟶ k`, sending every point to `1`, vanishes on the boundaries. -/
theorem configurationComplex_d_comp_permutationAugmentation :
    (configurationComplex k G X).d 1 0 ≫ eqToHom (configurationComplex_X k G X 0) ≫
      permutationAugmentation k G (Fin 1 ↪ X) = 0 := by
  rw [configurationComplex_d]
  simp

/-- The augmented complex of ordered configurations: the trivial representation `k` in degree
`0`, the permutation representation on the words of length `n` in degree `n ≥ 1`, and the
augmentation `TauCeti.permutationAugmentation`, sending every point to `1`, as the differential
out of degree `1`. -/
def augmentedConfigurationComplex : ChainComplex (Rep k G) ℕ :=
  (configurationComplex k G X).augment
    (eqToHom (configurationComplex_X k G X 0) ≫ permutationAugmentation k G (Fin 1 ↪ X))
    (configurationComplex_d_comp_permutationAugmentation k G X)

/-- The term in degree `0` is the trivial representation `k`. -/
@[simp]
theorem augmentedConfigurationComplex_X_zero :
    (augmentedConfigurationComplex k G X).X 0 = Rep.trivial k G k :=
  (rfl)

/-- The term in degree `n + 1` is the permutation representation on the words of length
`n + 1`. -/
@[simp]
theorem augmentedConfigurationComplex_X_succ (n : ℕ) :
    (augmentedConfigurationComplex k G X).X (n + 1) = Rep.ofMulAction k G (Fin (n + 1) ↪ X) :=
  (rfl)

/-- The differential out of degree `1` is the augmentation. -/
@[simp]
theorem augmentedConfigurationComplex_d_one_zero :
    (augmentedConfigurationComplex k G X).d 1 0 =
      eqToHom (augmentedConfigurationComplex_X_succ k G X 0) ≫
        permutationAugmentation k G (Fin 1 ↪ X) ≫
          eqToHom (augmentedConfigurationComplex_X_zero k G X).symm := by
  rw [← Category.assoc]
  -- the differential out of degree `1` is the augmentation by definition, and the `eqToHom`s
  -- are identities
  exact (Category.comp_id _).symm

/-- Above degree `1`, the differential is the alternating sum of the faces. -/
@[simp]
theorem augmentedConfigurationComplex_d_succ_succ (n : ℕ) :
    (augmentedConfigurationComplex k G X).d (n + 2) (n + 1) =
      eqToHom (augmentedConfigurationComplex_X_succ k G X (n + 1)) ≫
        configurationDifferential k G X (n + 1) ≫
          eqToHom (augmentedConfigurationComplex_X_succ k G X n).symm :=
  -- above degree `1`, the terms and differentials are those of the complex of ordered
  -- configurations, shifted up by one degree, by definition
  (ChainComplex.augment_d_succ_succ _ _ _ (n + 1) n).trans (configurationComplex_d k G X n)

/-- The term in degree `n` vanishes when `X` has fewer than `n` points. -/
theorem isZero_augmentedConfigurationComplex_X {n : ℕ} (hn : ENat.card X < n) :
    Limits.IsZero ((augmentedConfigurationComplex k G X).X n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [augmentedConfigurationComplex_X_succ, ← configurationComplex_X]
    exact isZero_configurationComplex_X k G X (by exact_mod_cast hn)

variable {k G X} in
/-- On words of length `1`, the alternating sum of faces is the augmentation, valued in the
multiples of the empty word. -/
private theorem configurationDifferential_zero_hom (c : MonoidAlgebra k (Fin 1 ↪ X)) :
    (configurationDifferential k G X 0).hom c =
      single default ((permutationAugmentation k G (Fin 1 ↪ X)).hom c) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, single_add]
  | single w r =>
    rw [configurationDifferential_single, permutationAugmentation_apply]
    simp [Unique.eq_default (configurationFace G X _ w)]

variable {k G X} in
/-- If `X` has at most one point, a chain of points is determined by its augmentation. -/
private theorem eq_single_of_subsingleton [Subsingleton X] (w : Fin 1 ↪ X)
    (c : MonoidAlgebra k (Fin 1 ↪ X)) :
    c = single w ((permutationAugmentation k G (Fin 1 ↪ X)).hom c) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, single_add, ← ha, ← hb]
  | single v r =>
    rw [permutationAugmentation_hom_single,
      Function.Embedding.ext fun i ↦ Subsingleton.elim (v i) (w i)]

/-- **Exactness of the augmentation**: a chain of points with coefficient sum zero is the image of a
chain of words of length `2`. This holds for every `X`, also if it has at most one point. -/
theorem exact_configurationDifferential_permutationAugmentation :
    Function.Exact (configurationDifferential k G X 1).hom
      (permutationAugmentation k G (Fin 1 ↪ X)).hom := by
  rcases lt_or_ge 1 (ENat.card X) with hX | hX
  · -- the augmentation takes the place of the differential to `k[∅]`
    exact fun c ↦ (by rw [configurationDifferential_zero_hom, single_eq_zero] :
      (configurationDifferential k G X 0).hom c = 0 ↔ _).symm.trans
        (exact_configurationDifferential k G X (n := 0) (by simpa using hX) c)
  · -- with at most one point, the augmentation is injective
    have : Subsingleton X := ENat.card_le_one_iff_subsingleton X |>.1 hX
    refine fun c ↦ ⟨fun hc ↦ ⟨0, ?_⟩, ?_⟩
    · rw [map_zero]
      refine MonoidAlgebra.ext (Finsupp.ext fun w ↦ ?_)
      rw [eq_single_of_subsingleton (G := G) w c, hc, single_zero]
    · rintro ⟨x, rfl⟩
      exact congr(($(configurationDifferential_comp_permutationAugmentation k G X)).hom x)

/-- The augmentation is onto when `X` is nonempty. -/
private theorem epi_permutationAugmentation [Nonempty X] :
    Epi (permutationAugmentation k G (Fin 1 ↪ X)) :=
  have : Nonempty (Fin 1 ↪ X) :=
    ⟨⟨fun _ ↦ Classical.arbitrary X, Function.injective_of_subsingleton _⟩⟩
  permutationAugmentation_epi k G (Fin 1 ↪ X)

/-- **Exactness of the augmented complex of ordered configurations** (Farmer; Kerz, Theorem 1).
The augmented complex is exact in every degree `n < |X|`, so for infinite `X` in every degree
(Weibel, K-book, Lemma VI.5.5.1). -/
theorem augmentedConfigurationComplex_exactAt {n : ℕ} (hn : (n : ℕ∞) < ENat.card X) :
    (augmentedConfigurationComplex k G X).ExactAt n := by
  rw [augmentedConfigurationComplex]
  match n with
  | 0 =>
    have : Nonempty X := (ENat.card_pos_iff_nonempty X).1 (by simpa using hn)
    have := epi_permutationAugmentation k G X
    refine (ChainComplex.augment_exactAt_zero_iff _ _ _).2 ?_
    infer_instance
  | 1 =>
    refine (ChainComplex.augment_exactAt_one_iff _ _ _).2 <|
      (ShortComplex.exact_iff_of_iso (S₂ := ShortComplex.mk _ _
        (configurationDifferential_comp_permutationAugmentation k G X)) ?_).2 <|
      (Rep.exact_iff_function_exact _).2
        (exact_configurationDifferential_permutationAugmentation k G X)
    exact ShortComplex.isoMk (eqToIso (configurationComplex_X k G X 1))
      (eqToIso (configurationComplex_X k G X 0)) (Iso.refl _)
      (by dsimp only; rw [configurationComplex_d]; simp) (by simp)
  | n + 2 =>
    exact (ChainComplex.augment_exactAt_add_two_iff _ _ _ n).2
      (configurationComplex_exactAt k G X (by exact_mod_cast hn))

/-- For infinite `X`, the augmented complex of ordered configurations is acyclic. -/
theorem augmentedConfigurationComplex_acyclic [Infinite X] :
    (augmentedConfigurationComplex k G X).Acyclic :=
  fun _ ↦ augmentedConfigurationComplex_exactAt k G X (by simp)

/-- The augmentation, as a chain map from the complex of ordered configurations to the trivial
representation `k` placed in degree `0`. -/
def configurationComplex.εToSingle₀ :
    configurationComplex k G X ⟶ (ChainComplex.single₀ (Rep k G)).obj (Rep.trivial k G k) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨eqToHom (configurationComplex_X k G X 0) ≫ permutationAugmentation k G (Fin 1 ↪ X),
      configurationComplex_d_comp_permutationAugmentation k G X⟩

/-- In degree `0`, the augmentation chain map is the augmentation `k[Fin 1 ↪ X] ⟶ k`. -/
@[simp]
theorem configurationComplex.εToSingle₀_f_zero :
    (configurationComplex.εToSingle₀ k G X).f 0 =
      eqToHom (configurationComplex_X k G X 0) ≫ permutationAugmentation k G (Fin 1 ↪ X) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- **The complex of ordered configurations of an infinite set resolves `k`.** For infinite `X`,
the augmentation is a quasi-isomorphism from the complex of ordered configurations to `k` placed
in degree `0` (Weibel, K-book, Lemma VI.5.5.1). -/
instance configurationComplex.quasiIso_εToSingle₀ [Infinite X] :
    QuasiIso (configurationComplex.εToSingle₀ k G X) := by
  have := epi_permutationAugmentation k G X
  have h₁ := augmentedConfigurationComplex_acyclic k G X 1
  rw [augmentedConfigurationComplex] at h₁
  rw [configurationComplex.εToSingle₀]
  exact ChainComplex.quasiIso_toSingle₀Equiv_symm _ _ _
    ((ChainComplex.augment_exactAt_one_iff _ _ _).1 h₁)
    fun n ↦ configurationComplex_exactAt k G X (by
      rw [ENat.card_eq_top_of_infinite]
      exact_mod_cast ENat.natCast_lt_top (n + 2))

variable {k G X} {H : Type*} [Group H] {Y : Type u} [MulAction H Y] {φ : G →* H}

/-- The map induced by an equivariant injection on the points commutes with the augmentations. -/
@[reassoc (attr := simp)]
theorem configurationMap_comp_permutationAugmentation (f : X →ₑ[φ] Y)
    (hf : Function.Injective f) :
    configurationMap k 1 f hf ≫ (Rep.resFunctor φ).map (permutationAugmentation k H (Fin 1 ↪ Y)) =
      permutationAugmentation k G (Fin 1 ↪ X) :=
  -- `configurationMap` is the linear extension of the map of words
  by rw [configurationMap]; exact MulActionHom.toRepRes_comp_permutationAugmentation _

/-- The chain map induced by an equivariant injection commutes with the augmentations, once the
restriction along `φ` of `k` placed in degree `0` is identified with `k` placed in degree `0`. -/
@[reassoc]
theorem configurationComplex.map_comp_εToSingle₀ (f : X →ₑ[φ] Y) (hf : Function.Injective f) :
    configurationComplex.map k f hf ≫
        ((Rep.resFunctor φ).mapHomologicalComplex _).map (configurationComplex.εToSingle₀ k H Y) ≫
          (HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor φ) _ 0).hom.app
            (Rep.trivial k H k) =
      configurationComplex.εToSingle₀ k G X := by
  have h : (configurationComplex.map k f hf).f 0 ≫
      (Rep.resFunctor φ).map ((configurationComplex.εToSingle₀ k H Y).f 0) =
        (configurationComplex.εToSingle₀ k G X).f 0 := by
    simp only [configurationComplex.map_f, configurationComplex.εToSingle₀_f_zero,
      Rep.resMap_comp, Rep.resMap_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    -- the term in degree `0` of `k` placed in degree `0` is `k`, by definition
    exact congrArg (eqToHom (configurationComplex_X k G X 0) ≫ ·)
      (configurationMap_comp_permutationAugmentation f hf)
  refine HomologicalComplex.to_single_hom_ext ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  -- `singleObjXSelf _ 0 _` is `Iso.refl _`, and `k` with the trivial action of `H`, restricted
  -- along `φ`, is `k` with the trivial action of `G`, both by definition, so the last two
  -- factors are identities
  exact h

end Augmentation

/-! ### Coinvariants

The homology of the complex `C_*(X)_G` of coinvariants, whose term in degree `n` is spanned by the
orbits of `G` on the words of length `n + 1`. -/

section Coinvariants

open Representation

variable (k : Type u) [CommRing k] (G : Type v) [Group G] (X : Type w) [MulAction G X]

/-- The complex `C_*(X)_G` of `G`-coinvariants of the complex of ordered configurations of `X`. The
body is exposed and `implicit_reducible`, so that the homology of this complex is identified with
that of the image of `configurationComplex k G X` under `Rep.coinvariantsFunctor k G`. -/
@[expose, implicit_reducible]
def configurationComplex.coinvariants : ChainComplex (ModuleCat k) ℕ :=
  ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj (configurationComplex k G X)

namespace configurationComplex

variable {G X}

variable (G) in
/-- The class in `C_n(X)_G` of an ordered configuration `w` of `n + 1` points of `X`. -/
def coinvariantsWord {n : ℕ} (w : Fin (n + 1) ↪ X) : (coinvariants k G X).X n :=
  ((Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X n).symm)).hom
    (Coinvariants.mk (ofMulAction k G (Fin (n + 1) ↪ X)) (single w 1))

variable (G) in
/-- The class of `w` is the image of the basis chain `single w 1` under the projection to the
coinvariants, transported along the identification `configurationComplex_X` of the terms. -/
theorem coinvariantsWord_def {n : ℕ} (w : Fin (n + 1) ↪ X) :
    coinvariantsWord k G w =
      ((Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X n).symm)).hom
        (Coinvariants.mk (ofMulAction k G (Fin (n + 1) ↪ X)) (single w 1)) :=
  (rfl)

variable (G) in
/-- The identification `configurationComplex_X` of the terms carries the class of `w` to the class
of the basis chain `single w 1`. -/
theorem coinvariantsFunctor_map_eqToHom_coinvariantsWord {n : ℕ} (w : Fin (n + 1) ↪ X) :
    ((Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X n))).hom
        (coinvariantsWord k G w) =
      Coinvariants.mk (ofMulAction k G (Fin (n + 1) ↪ X)) (single w 1) := by
  rw [coinvariantsWord, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
    eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- Translating a word does not change its class in the coinvariants. -/
@[simp]
theorem coinvariantsWord_smul {n : ℕ} (g : G) (w : Fin (n + 1) ↪ X) :
    coinvariantsWord k G (g • w) = coinvariantsWord k G w := by
  rw [coinvariantsWord, ← ofMulAction_single, Coinvariants.mk_self_apply, coinvariantsWord]

variable (G X) in
/-- The classes of the words span `C_n(X)_G`. -/
theorem span_range_coinvariantsWord (n : ℕ) :
    Submodule.span k (Set.range (coinvariantsWord (X := X) k G (n := n))) = ⊤ := by
  have hsurj : Function.Surjective (((Rep.coinvariantsFunctor k G).map
      (eqToHom (configurationComplex_X k G X n).symm)).hom ∘ₗ
        Coinvariants.mk (ofMulAction k G (Fin (n + 1) ↪ X))) := by
    rw [LinearMap.coe_comp]
    exact ((ModuleCat.epi_iff_surjective _).1 inferInstance).comp (Coinvariants.mk_surjective _)
  have hrange : Set.range (coinvariantsWord (X := X) k G (n := n)) =
      (((Rep.coinvariantsFunctor k G).map
        (eqToHom (configurationComplex_X k G X n).symm)).hom ∘ₗ
          Coinvariants.mk (ofMulAction k G (Fin (n + 1) ↪ X))) ''
            Set.range (MonoidAlgebra.basis (Fin (n + 1) ↪ X) k) := by
    rw [← Set.range_comp]
    exact congrArg Set.range <| funext fun w ↦ by
      rw [Function.comp_apply, MonoidAlgebra.basis_apply, LinearMap.comp_apply, coinvariantsWord]
  rw [hrange, ← Submodule.map_span, (MonoidAlgebra.basis (Fin (n + 1) ↪ X) k).span_eq,
    Submodule.map_top, LinearMap.range_eq_top.2 hsurj]

/-- The differential of `C_*(X)_G` on the class of a word is the alternating sum of the classes of
its faces. -/
@[simp]
theorem coinvariants_d_coinvariantsWord {n : ℕ} (w : Fin (n + 2) ↪ X) :
    ((coinvariants k G X).d (n + 1) n).hom (coinvariantsWord k G w) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • coinvariantsWord k G (configurationFace G X i w) := by
  have h : (coinvariants k G X).d (n + 1) n =
      (Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X (n + 1))) ≫
        (Rep.coinvariantsFunctor k G).map (configurationDifferential k G X (n + 1)) ≫
          (Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X n).symm) := by
    simp [coinvariants, ← Functor.map_comp]
  rw [h, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    coinvariantsFunctor_map_eqToHom_coinvariantsWord,
    Rep.coinvariantsFunctor_map_hom (f := configurationDifferential k G X (n + 1)),
    Coinvariants.map_mk, configurationDifferential_single]
  simp only [map_sum, map_zsmul, coinvariantsWord]

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

variable (G) in
/-- The linear map out of `C_n(X)_G` determined by a function on the words of length `n + 1` which
is constant on the orbits of `G`. -/
def coinvariantsDesc {n : ℕ} (f : (Fin (n + 1) ↪ X) → M) (hf : ∀ (g : G) w, f (g • w) = f w) :
    (coinvariants k G X).X n →ₗ[k] M :=
  ofMulActionCoinvariantsLift f hf ∘ₗ
    ((Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X n))).hom

/-- The map `configurationComplex.coinvariantsDesc G f hf` sends the class of `w` to `f w`. -/
@[simp]
theorem coinvariantsDesc_coinvariantsWord {n : ℕ} (f : (Fin (n + 1) ↪ X) → M)
    (hf : ∀ (g : G) w, f (g • w) = f w) (w : Fin (n + 1) ↪ X) :
    coinvariantsDesc G f hf (coinvariantsWord k G w) = f w := by
  rw [coinvariantsDesc, LinearMap.comp_apply, coinvariantsFunctor_map_eqToHom_coinvariantsWord]
  simp

/-- Linear maps out of `C_n(X)_G` agreeing on the classes of the words are equal. -/
@[ext high]
theorem coinvariants_X_hom_ext {N : Type*} [AddCommMonoid N] [Module k N] {n : ℕ}
    {f g : (coinvariants k G X).X n →ₗ[k] N}
    (h : ∀ w, f (coinvariantsWord k G w) = g (coinvariantsWord k G w)) : f = g :=
  LinearMap.ext_on_range (span_range_coinvariantsWord k G X n) h

section Pretransitive

variable (k)

variable (G) in
/-- If `G` acts `(n + 1)`-transitively on `X`, all words of length `n + 1` have the same class. -/
theorem coinvariantsWord_eq_coinvariantsWord {n : ℕ} [MulAction.IsMultiplyPretransitive G X (n + 1)]
    (v w : Fin (n + 1) ↪ X) : coinvariantsWord k G v = coinvariantsWord k G w := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v w
  rw [coinvariantsWord_smul]

/-- If `G` acts `(n + 1)`-transitively on `X`, the differential `C_(n + 1)(X)_G ⟶ C_n(X)_G` sends
the class of every word to `0` when `n` is even, and to the common class of the words of length
`n + 1` when `n` is odd: the faces all have the same class, and their signs sum to `0` or `1`. -/
theorem coinvariants_d_coinvariantsWord_of_isMultiplyPretransitive {n : ℕ}
    [MulAction.IsMultiplyPretransitive G X (n + 1)] (w : Fin (n + 2) ↪ X) (v : Fin (n + 1) ↪ X) :
    ((coinvariants k G X).d (n + 1) n).hom (coinvariantsWord k G w) =
      if Even n then 0 else coinvariantsWord k G v := by
  rw [coinvariants_d_coinvariantsWord,
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (coinvariantsWord_eq_coinvariantsWord k G _ v),
    ← Finset.sum_smul, Fin.sum_neg_one_pow]
  simp only [Nat.even_add, even_two, iff_true, ite_smul, zero_smul, one_smul]

variable (G X)

/-- If `n` is odd and `G` acts `n`-transitively on `X`, the differential of `C_*(X)_G` out of
degree `n` vanishes. -/
theorem coinvariants_d_eq_zero {n : ℕ} (hn : Odd n) [MulAction.IsMultiplyPretransitive G X n]
    (m : ℕ) : (coinvariants k G X).d n m = 0 := by
  by_cases hm : m + 1 = n
  · subst hm
    ext w
    rw [coinvariants_d_coinvariantsWord_of_isMultiplyPretransitive k w (configurationFace G X 0 w),
      ite_eq_left (by simpa [Nat.odd_add_one] using hn), ModuleCat.hom_zero, LinearMap.zero_apply]
  · exact (coinvariants k G X).shape _ _ hm

variable {G X} in
/-- If `n` is odd and `G` acts `n`-transitively on `X`, the class of every word of length `n + 1` is
a cycle of `C_*(X)_G`. -/
theorem coinvariantsWord_mem_ker_d {n : ℕ} (hn : Odd n) [MulAction.IsMultiplyPretransitive G X n]
    (w : Fin (n + 1) ↪ X) (m : ℕ) :
    coinvariantsWord k G w ∈ LinearMap.ker ((coinvariants k G X).d n m).hom := by
  rw [coinvariants_d_eq_zero k G X hn, ModuleCat.hom_zero, LinearMap.ker_zero]
  exact Submodule.mem_top

/-- **The coinvariants of the configuration complex are exact in the range of transitivity.** If
`G` acts `(n + 1)`-transitively on `X` and `n ≠ 0`, then `C_*(X)_G` is exact in degree `n`, except
when `n` is odd and `X` has exactly `n + 1` points. In the excluded case `C_(n + 1)(X)` vanishes and
the homology is free of rank one on the class of the words of length `n + 1`. -/
theorem coinvariants_exactAt {n : ℕ} (hn : n ≠ 0) [MulAction.IsMultiplyPretransitive G X (n + 1)]
    (hX : Odd n → ENat.card X ≠ n + 1) : (coinvariants k G X).ExactAt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [HomologicalComplex.exactAt_iff_range_eq_ker _ (i := m + 2) (k := m) (by simp) (by simp)]
  refine le_antisymm (HomologicalComplex.range_d_le_ker_d _ _ _ _) fun x hx ↦ ?_
  rcases isEmpty_or_nonempty (Fin (m + 2) ↪ X) with hw | ⟨⟨w⟩⟩
  · have := span_range_coinvariantsWord k G X (m + 1)
    rw [Set.range_eq_empty, Submodule.span_empty] at this
    rw [(Submodule.mem_bot k).1 (this ▸ Submodule.mem_top : x ∈ ⊥)]
    exact zero_mem _
  have hcard : (m + 2 : ℕ) ≤ ENat.card X := by
    simpa using ENat.card_le_card_of_injective w.injective
  obtain ⟨r, rfl⟩ : ∃ r : k, r • coinvariantsWord k G w = x := by
    have hspan := span_range_coinvariantsWord k G X (m + 1)
    have : Nonempty (Fin (m + 1 + 1) ↪ X) := ⟨w⟩
    rw [(Set.range_eq_singleton_iff (y := coinvariantsWord k G w)).2
      fun v ↦ coinvariantsWord_eq_coinvariantsWord k G v w] at hspan
    exact Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top)
  rcases Nat.even_or_odd m with hm | hm
  · have hlt : ((m + 2 : ℕ) : ℕ∞) < ENat.card X :=
      hcard.lt_of_ne fun h ↦ hX (by simpa [Nat.odd_add_one] using hm)
        (h.symm.trans (Nat.cast_succ _))
    obtain ⟨v, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
      (s := (∅ : Set X)) (n := m + 3)
      (by simpa only [Set.ncard_empty, Nat.cast_zero, zero_add] using
        (Nat.cast_succ (m + 2)).trans_le (Order.add_one_le_of_lt hlt))
    refine Submodule.smul_mem _ r ⟨coinvariantsWord k G v, ?_⟩
    rw [coinvariants_d_coinvariantsWord_of_isMultiplyPretransitive k v w,
      ite_eq_right (by simpa [Nat.even_add_one] using hm)]
  · have := MulAction.isMultiplyPretransitive_of_le' (G := G) (α := X) (m := m + 1)
      (n := m + 2) (by omega) hcard
    have h := congrArg (coinvariantsDesc G (fun _ ↦ (1 : k)) fun _ _ ↦ rfl)
      (LinearMap.mem_ker.1 hx)
    rw [map_smul, coinvariants_d_coinvariantsWord_of_isMultiplyPretransitive k w
      (configurationFace G X 0 w)] at h
    simp [show r = 0 by simpa [Nat.not_even_iff_odd.2 hm] using h]

end Pretransitive

section Zero

variable (k G X)

/-- In degree `0`, a chain of coinvariants differs by a boundary from its augmentation times the
class of any given point. -/
private theorem sub_smul_coinvariantsWord_mem_range (w : Fin 1 ↪ X) (c : (coinvariants k G X).X 0) :
    c - coinvariantsDesc G (fun _ ↦ (1 : k)) (fun _ _ ↦ rfl) c • coinvariantsWord k G w ∈
      LinearMap.range ((coinvariants k G X).d 1 0).hom := by
  let T := LinearMap.id - (coinvariantsDesc (X := X) (n := 0) G (fun _ ↦ (1 : k))
    fun _ _ ↦ rfl).smulRight (coinvariantsWord k G w)
  suffices h : ∀ v, T (coinvariantsWord k G v) ∈ LinearMap.range ((coinvariants k G X).d 1 0).hom by
    simpa [T] using (Submodule.image_span_subset T _ _).2 (Set.forall_mem_range.2 h)
      ⟨c, span_range_coinvariantsWord k G X 0 ▸ Submodule.mem_top, rfl⟩
  intro v
  have hT : T (coinvariantsWord k G v) = coinvariantsWord k G v - coinvariantsWord k G w := by
    simp [T]
  rw [hT]
  by_cases hvw : v 0 = w 0
  · rw [show v = w from DFunLike.ext _ _ (Fin.forall_fin_one.2 hvw), sub_self]
    exact zero_mem _
  -- the word `(w, v)` has boundary `v - w`
  have hv : w 0 ∉ Set.range v := by
    rintro ⟨i, hi⟩
    exact hvw ((congrArg v (Fin.fin_one_eq_zero i)).symm.trans hi)
  have h : configurationFace G X 1 (Fin.Embedding.cons v hv) = w :=
    DFunLike.ext _ _ (Fin.forall_fin_one.2 (by simp))
  refine ⟨coinvariantsWord k G (Fin.Embedding.cons v hv), ?_⟩
  rw [coinvariants_d_coinvariantsWord, Fin.sum_univ_two, configurationFace_zero_cons, h]
  simp [sub_eq_add_neg]

/-- The augmentation of the chains of degree `0` vanishes on boundaries. -/
private theorem coinvariantsDesc_one_comp_d :
    coinvariantsDesc (X := X) (n := 0) G (fun _ ↦ (1 : k)) (fun _ _ ↦ rfl) ∘ₗ
      ((coinvariants k G X).d 1 0).hom = 0 :=
  coinvariants_X_hom_ext fun v ↦ by
    rw [LinearMap.comp_apply, coinvariants_d_coinvariantsWord, map_sum]
    simp [Fin.sum_univ_two]

/-- For nonempty `X`, the homology `H_0(C_*(X)_G)` is `k`, by the augmentation sending the class of
every point to `1`. The action need not be transitive. -/
def coinvariantsHomologyZeroEquiv [Nonempty X] : (coinvariants k G X).homology 0 ≃ₗ[k] k :=
  let w : Fin 1 ↪ X := Equiv.embeddingUnique.symm (Classical.arbitrary X)
  (coinvariants k G X).homologyLinearEquivOfSurjective (n := 0) (m := 0) (p := 1) (by simp)
    (by simp) (coinvariantsDesc G (fun _ ↦ (1 : k)) (fun _ _ ↦ rfl) ∘ₗ Submodule.subtype _)
    (Function.RightInverse.surjective (g := fun r ↦ ⟨r • coinvariantsWord k G w, by simp⟩)
      fun r ↦ by simp)
    (fun z ↦ by
      rw [LinearMap.comp_apply, Submodule.subtype_apply]
      refine ⟨fun hz ↦ ?_, ?_⟩
      · have h := sub_smul_coinvariantsWord_mem_range k G X w z
        rwa [hz, zero_smul, sub_zero] at h
      · rintro ⟨c, hc⟩
        rw [← hc, ← LinearMap.comp_apply, coinvariantsDesc_one_comp_d, LinearMap.zero_apply])

/-- The isomorphism `H_0(C_*(X)_G) ≃ k` sends the homology class of a chain to its augmentation. -/
@[simp]
theorem coinvariantsHomologyZeroEquiv_moduleCatKerHomologyClass [Nonempty X] {m : ℕ}
    (hm : (ComplexShape.down ℕ).next 0 = m)
    (z : LinearMap.ker ((coinvariants k G X).d 0 m).hom) :
    coinvariantsHomologyZeroEquiv k G X ((coinvariants k G X).moduleCatKerHomologyClass hm z) =
      coinvariantsDesc G (fun _ ↦ (1 : k)) (fun _ _ ↦ rfl) (z : (coinvariants k G X).X 0) := by
  obtain rfl : 0 = m := by simpa using hm
  rw [coinvariantsHomologyZeroEquiv,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    LinearMap.comp_apply, Submodule.subtype_apply]

/-- The inverse of the isomorphism `H_0(C_*(X)_G) ≃ k` sends `r` to `r` times the homology class of
any point. -/
theorem coinvariantsHomologyZeroEquiv_symm_apply [Nonempty X] {m : ℕ}
    (hm : (ComplexShape.down ℕ).next 0 = m) (w : Fin 1 ↪ X) (r : k) :
    (coinvariantsHomologyZeroEquiv k G X).symm r =
      r • (coinvariants k G X).moduleCatKerHomologyClass hm ⟨coinvariantsWord k G w, by simp⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  simp

end Zero

end configurationComplex

end Coinvariants

end TauCeti
