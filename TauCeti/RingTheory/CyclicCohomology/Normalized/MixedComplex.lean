/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.MixedComplex.Extend
public import TauCeti.Algebra.Homology.MixedComplex.SBI
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Map
import TauCeti.Algebra.Homology.MixedComplex.DegreeZero
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The normalized Hochschild mixed complex

The normalized Hochschild chains `C_n(A/R)` of an `R`-algebra `A`, with the Hochschild boundary
`b` and Connes' operator `B` (`TauCeti.normalizedHochschildChains.chainComplex`,
`TauCeti.normalizedHochschildChains.B`), form a mixed complex graded by `ℕ`: `b² = 0`, `B² = 0`,
`bB + Bb = 0` in positive degrees and `bB = 0` from degree `0`. Extended by zero into negative
degrees it is a mixed complex graded by `ℤ`,
`TauCeti.normalizedHochschildChains.mixedComplex R A`, whose underlying `b`-complex is the
extension by zero of the normalized Hochschild complex.

## Main definitions

* `TauCeti.normalizedHochschildChains.BFamily`: Connes' operator as the family of maps
  `C_a ⟶ C_b` of `ModuleCat R`, zero unless `b = a + 1`.
* `TauCeti.normalizedHochschildChains.mixedComplex`: the normalized Hochschild mixed complex.
* `TauCeti.normalizedHochschildChains.mixedComplexMap`: the morphism of mixed complexes induced by
  an algebra homomorphism.
* `TauCeti.normalizedHochschildChains.mixedComplexHomologyIso`: its `b`-homology in natural
  degrees is normalized Hochschild homology.
* `TauCeti.normalizedHochschildChains.cyclicHomologyZeroIso`: `HC_0(A) ≅ HH_0(A)`.
* `TauCeti.normalizedHochschildChains.relativeCyclicHomology ε q`: the cyclic homology of an
  augmented algebra relative to its augmentation ideal.

## Main results

* `TauCeti.normalizedHochschildChains.mixedComplex_complex`: its underlying `b`-complex is the
  normalized Hochschild complex extended by zero.
* `TauCeti.normalizedHochschildChains.mixedComplex_B`: its operator `B` in natural degrees is
  Connes' operator.
* `TauCeti.normalizedHochschildChains.mixedComplexMap_id`,
  `TauCeti.normalizedHochschildChains.mixedComplexMap_comp`: functoriality.
* `TauCeti.normalizedHochschildChains.relativeCyclicHomology_eq_ker`: relative cyclic homology is
  the kernel of the idempotent `A → k → A` on cyclic homology.
* `mixedComplexHomologyIso_hom_cyclicHomologyB_homologyMap_toCyclic_apply`: the composite
  `HH_n(A) → HC_n(A) → HH_{n+1}(A)` in Connes' `SBI` sequence is `homologyB`.
* `TauCeti.normalizedHochschildChains.cyclicHomologyZeroIso_hom_homologyMap_cyclicMap_apply`:
  naturality of `HC_0(A) ≅ HH_0(A)`.
* `TauCeti.normalizedHochschildChains.isZero_mixedComplex_self_X`,
  `TauCeti.normalizedHochschildChains.isZero_mixedComplex_self_homology`: the mixed complex of the
  ground ring over itself and its `b`-homology vanish away from degree zero.
* `TauCeti.normalizedHochschildChains.isZero_mixedComplex_self_cyclic_homology_of_odd`: the cyclic
  homology of the ground ring over itself vanishes in odd degrees.

## References

* J.-L. Loday, *Cyclic Homology*, §2.1 (normalized Hochschild mixed complex).
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

namespace normalizedHochschildChains

variable (R A : Type*) [CommRing R] [Ring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- Connes' operator on normalized Hochschild chains as a family of maps
`(chainComplex R A).X a ⟶ (chainComplex R A).X b`, equal to `B` when `b = a + 1` and zero
otherwise. -/
noncomputable def BFamily (a b : ℕ) : (chainComplex R A).X a ⟶ (chainComplex R A).X b :=
  if h : a + 1 = b then
    (chainComplexXIso R A a).hom ≫ ModuleCat.ofHom (B R A a) ≫
      (chainComplexXIso R A (a + 1)).inv ≫ eqToHom (congrArg (chainComplex R A).X h)
  else 0

lemma BFamily_succ (a : ℕ) :
    BFamily R A a (a + 1) =
      (chainComplexXIso R A a).hom ≫ ModuleCat.ofHom (B R A a) ≫
        (chainComplexXIso R A (a + 1)).inv := by
  simp [BFamily]

lemma BFamily_of_ne (a b : ℕ) (h : a + 1 ≠ b) : BFamily R A a b = 0 := by
  simp [BFamily, h]

lemma BFamily_BFamily (a b c : ℕ) : BFamily R A a b ≫ BFamily R A b c = 0 := by
  by_cases h₁ : a + 1 = b
  · subst h₁
    by_cases h₂ : a + 1 + 1 = c
    · subst h₂
      simp only [BFamily_succ, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (ModuleCat.ofHom (B R A a)), ← ModuleCat.ofHom_comp, B_B]
      simp
    · rw [BFamily_of_ne R A _ _ h₂, Limits.comp_zero]
  · rw [BFamily_of_ne R A _ _ h₁, Limits.zero_comp]

/-- `b` followed by `B`, as a composite in the native complex. -/
lemma d_comp_BFamily_succ (n : ℕ) :
    (chainComplex R A).d (n + 1) n ≫ BFamily R A n (n + 1) =
      (chainComplexXIso R A (n + 1)).hom ≫ ModuleCat.ofHom (B R A n ∘ₗ b R A n) ≫
        (chainComplexXIso R A (n + 1)).inv := by
  rw [BFamily_succ, chainComplex_d_assoc, ModuleCat.ofHom_comp, Category.assoc]

/-- `B` followed by `b`, as a composite in the native complex. -/
lemma BFamily_succ_comp_d (n : ℕ) :
    BFamily R A n (n + 1) ≫ (chainComplex R A).d (n + 1) n =
      (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (b R A n ∘ₗ B R A n) ≫
        (chainComplexXIso R A n).inv := by
  rw [BFamily_succ, (Iso.eq_comp_inv _).mpr (chainComplex_d R A n), ModuleCat.ofHom_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The relation `b B + B b = 0` between the normalized Hochschild boundary and Connes'
operator, in positive degree `n + 1` of the native complex. -/
lemma d_comp_BFamily_add_BFamily_comp_d (n : ℕ) :
    (chainComplex R A).d (n + 1) n ≫ BFamily R A n (n + 1) +
      BFamily R A (n + 1) (n + 1 + 1) ≫ (chainComplex R A).d (n + 1 + 1) (n + 1) = 0 := by
  simp only [d_comp_BFamily_succ, BFamily_succ_comp_d, ← Preadditive.comp_add,
    ← Preadditive.add_comp, ← ModuleCat.ofHom_add, add_comm (B R A n ∘ₗ b R A n), b_B_add_B_b,
    ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]

/-- The relation `b B = 0` from degree `0` of the native complex, where the outgoing Hochschild
boundary vanishes. -/
lemma BFamily_comp_d_zero : BFamily R A 0 1 ≫ (chainComplex R A).d 1 0 = 0 := by
  simp [BFamily_succ_comp_d]

/-- **The normalized Hochschild mixed complex**: normalized Hochschild chains with `b` and
Connes' operator `B`, extended by zero into negative degrees. -/
noncomputable def mixedComplex : MixedComplex (ModuleCat.{_} R) :=
  MixedComplex.extendNat (chainComplex R A) (BFamily R A) (BFamily_of_ne R A) (BFamily_BFamily R A)
    (d_comp_BFamily_add_BFamily_comp_d R A) (BFamily_comp_d_zero R A)

/-- The underlying `b`-complex of the normalized Hochschild mixed complex is the normalized
Hochschild complex extended by zero. -/
@[simp]
lemma mixedComplex_complex :
    (mixedComplex R A).complex =
      (chainComplex R A).extend ComplexShape.embeddingDownNatDownInt :=
  MixedComplex.extendNat_complex ..

open ComplexShape in
/-- In natural degrees, the operator `B` of the normalized Hochschild mixed complex is Connes'
operator. -/
lemma mixedComplex_B (n : ℕ) :
    (mixedComplex R A).B n (n + 1 : ℕ) =
      ((chainComplex R A).extendXIso _ (embeddingDownNatDownInt_f n)).hom ≫
        (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (B R A n) ≫
        (chainComplexXIso R A (n + 1)).inv ≫
        ((chainComplex R A).extendXIso _ (embeddingDownNatDownInt_f (n + 1))).inv := by
  dsimp only [mixedComplex]
  rw [MixedComplex.extendNat_B_natCast, BFamily_succ, Category.assoc, Category.assoc]

section Functoriality

universe u v

variable {R : Type u} {A A' A'' : Type v} [CommRing R] [Ring A] [Ring A'] [Ring A'']
  [Algebra R A] [Algebra R A'] [Algebra R A'']

/-- The chain map induced by an algebra homomorphism commutes with Connes' operator. -/
@[reassoc]
lemma chainMap_f_BFamily (f : A →ₐ[R] A') (a b : ℕ) :
    (chainMap f).f a ≫ BFamily R A' a b = BFamily R A a b ≫ (chainMap f).f b := by
  by_cases h : a + 1 = b
  · subst h
    rw [← cancel_mono (chainComplexXIso R A' (a + 1)).hom, BFamily_succ, BFamily_succ]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, chainMap_f,
      Iso.inv_hom_id_assoc, reassoc_of% chainMap_f, ← ModuleCat.ofHom_comp, B_comp_map]
  · rw [BFamily_of_ne _ _ _ _ h, BFamily_of_ne _ _ _ _ h, Limits.comp_zero, Limits.zero_comp]

/-- The morphism of normalized Hochschild mixed complexes induced by an algebra homomorphism. -/
@[no_expose]
noncomputable def mixedComplexMap (f : A →ₐ[R] A') : mixedComplex R A ⟶ mixedComplex R A' :=
  MixedComplex.extendNatMap _ _ _ _ _ _ _ _ (chainMap f) (chainMap_f_BFamily f)

/-- The `b`-chain map underlying `mixedComplexMap f` is the extension by zero of `chainMap f`. -/
lemma mixedComplexMap_hom (f : A →ₐ[R] A') : (mixedComplexMap f).hom =
    HomologicalComplex.extendMap (chainMap f) ComplexShape.embeddingDownNatDownInt :=
  MixedComplex.extendNatMap_hom ..

/-- The identity homomorphism induces the identity of the normalized Hochschild mixed complex. -/
@[simp]
lemma mixedComplexMap_id : mixedComplexMap (AlgHom.id R A) = 𝟙 (mixedComplex R A) := by
  ext1
  rw [mixedComplexMap_hom, chainMap_id]
  exact HomologicalComplex.extendMap_id _ _

/-- The induced morphisms of normalized Hochschild mixed complexes compose. -/
lemma mixedComplexMap_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') :
    mixedComplexMap (g.comp f) = mixedComplexMap f ≫ mixedComplexMap g := by
  ext1
  rw [MixedComplex.comp_hom, mixedComplexMap_hom, mixedComplexMap_hom, mixedComplexMap_hom,
    chainMap_comp]
  exact HomologicalComplex.extendMap_comp _ _ _

/-- The isomorphism of normalized Hochschild mixed complexes induced by an isomorphism of
algebras. -/
@[simps]
noncomputable def mixedComplexCongr (e : A ≃ₐ[R] A') : mixedComplex R A ≅ mixedComplex R A' where
  hom := mixedComplexMap (e : A →ₐ[R] A')
  inv := mixedComplexMap (e.symm : A' →ₐ[R] A)
  hom_inv_id := by rw [← mixedComplexMap_comp, AlgEquiv.symm_comp, mixedComplexMap_id]
  inv_hom_id := by rw [← mixedComplexMap_comp, AlgEquiv.comp_symm, mixedComplexMap_id]

/-- The maps on cyclic homology induced by algebra homomorphisms compose. -/
@[reassoc]
lemma homologyMap_cyclicMap_mixedComplexMap_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') (q : ℤ) :
    HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap (g.comp f))) q =
      HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap f)) q ≫
        HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap g)) q := by
  rw [mixedComplexMap_comp, MixedComplex.cyclicMap_comp, HomologicalComplex.homologyMap_comp]

open ComplexShape in
variable (R A) in
/-- In natural degrees, the `b`-homology of the normalized Hochschild mixed complex is normalized
Hochschild homology. The integer degree `i` is a separate argument, so that it can be an expression
such as `m - 1`. -/
@[no_expose]
noncomputable def mixedComplexHomologyIso (n : ℕ) {i : ℤ} (h : n = i) :
    (mixedComplex R A).complex.homology i ≅ (chainComplex R A).homology n :=
  -- the complex underlying `mixedComplex R A` is by definition the extension by zero, as recorded
  -- in `mixedComplex_complex`; the lemmas on this isomorphism use the same identification
  (chainComplex R A).extendHomologyIso embeddingDownNatDownInt h

open ComplexShape in
variable (R A) in
/-- `mixedComplexHomologyIso` is the identification of the homology of an extension by zero, applied
to the normalized Hochschild complex. -/
lemma mixedComplexHomologyIso_eq_extendHomologyIso (n : ℕ) {i : ℤ} (h : n = i) :
    mixedComplexHomologyIso R A n h =
      (chainComplex R A).extendHomologyIso embeddingDownNatDownInt h :=
  (rfl)

open ComplexShape in
variable (R A) in
/-- `mixedComplexHomologyIso` sends the class of a cycle of the extension by zero to the class of
the corresponding cycle of the normalized Hochschild complex. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma homologyπ_mixedComplexHomologyIso_hom (n : ℕ) {i : ℤ} (h : n = i) :
    (mixedComplex R A).complex.homologyπ i ≫ (mixedComplexHomologyIso R A n h).hom =
      ((chainComplex R A).extendCyclesIso embeddingDownNatDownInt h).hom ≫
        (chainComplex R A).homologyπ n :=
  -- `(mixedComplex R A).complex` is the extension by zero by definition (`mixedComplex_complex`)
  (chainComplex R A).homologyπ_extendHomologyIso_hom embeddingDownNatDownInt h

open ComplexShape in
variable (R A) in
/-- The inverse of `mixedComplexHomologyIso` sends the class of a cycle of the normalized Hochschild
complex to the class of the corresponding cycle of the extension by zero. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma homologyπ_mixedComplexHomologyIso_inv (n : ℕ) {i : ℤ} (h : n = i) :
    (chainComplex R A).homologyπ n ≫ (mixedComplexHomologyIso R A n h).inv =
      ((chainComplex R A).extendCyclesIso embeddingDownNatDownInt h).inv ≫
        (mixedComplex R A).complex.homologyπ i :=
  -- `(mixedComplex R A).complex` is the extension by zero by definition (`mixedComplex_complex`)
  (chainComplex R A).homologyπ_extendHomologyIso_inv embeddingDownNatDownInt h

/-- The identification of the `b`-homology with normalized Hochschild homology is natural. -/
@[simp]
lemma mixedComplexHomologyIso_hom_homologyMap_apply (f : A →ₐ[R] A') (n : ℕ) {i : ℤ} (h : n = i)
    (x : (mixedComplex R A).complex.homology i) :
    (mixedComplexHomologyIso R A' n h).hom
        (HomologicalComplex.homologyMap (mixedComplexMap f).hom i x) =
      homologyMap f n ((mixedComplexHomologyIso R A n h).hom x) := by
  rw [← hom_homologyMap_chainMap, mixedComplexMap_hom]
  -- `(mixedComplex R A).complex` is the extension by zero by definition (`mixedComplex_complex`)
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.extendHomologyIso_hom_naturality (chainMap f) _ h) x

end Functoriality

section Homology

open ComplexShape

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- `mixedComplex_B` with the integer degrees as separate arguments. -/
private lemma mixedComplex_B_extendXIso_hom (n : ℕ) {i j : ℤ} (hi : n = i)
    (hj : (n + 1 : ℕ) = j) :
    (mixedComplex R A).B i j ≫ ((chainComplex R A).extendXIso embeddingDownNatDownInt hj).hom ≫
        (chainComplexXIso R A (n + 1)).hom =
      ((chainComplex R A).extendXIso embeddingDownNatDownInt hi).hom ≫
        (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (B R A n) := by
  subst hi hj
  -- `(mixedComplex R A).complex` is the extension by zero by definition (`mixedComplex_complex`),
  -- so `extendXIso` applies to its terms, as in the statement of `mixedComplex_B`
  exact (Iso.eq_comp_inv (Z := ((chainComplex R A).extend embeddingDownNatDownInt).X n)
    ((chainComplex R A).extendXIso _ (embeddingDownNatDownInt_f (n + 1)) ≪≫
      chainComplexXIso R A (n + 1))).1 <|
    (mixedComplex_B R A n).trans (by simp only [Iso.trans_inv, Category.assoc]; rfl)

/-- `mixedComplexHomologyIso` sends the class of a cycle to the class of any cycle with the same
underlying chain. -/
private lemma mixedComplexHomologyIso_hom_homologyπ (n : ℕ) {i : ℤ} (h : n = i)
    (z : (mixedComplex R A).complex.cycles i) :
    ∃ w : (chainComplex R A).cycles n,
      (mixedComplexHomologyIso R A n h).hom ((mixedComplex R A).complex.homologyπ i z) =
        (chainComplex R A).homologyπ n w ∧
      (chainComplex R A).iCycles n w =
        ((chainComplex R A).extendXIso embeddingDownNatDownInt h).hom
          ((mixedComplex R A).complex.iCycles i z) :=
  -- `(mixedComplex R A).complex` is the extension by zero by definition (`mixedComplex_complex`)
  ⟨((chainComplex R A).extendCyclesIso embeddingDownNatDownInt h).hom z,
    homologyπ_mixedComplexHomologyIso_hom_apply R A n h z,
    ConcreteCategory.congr_hom
      ((chainComplex R A).extendCyclesIso_hom_iCycles embeddingDownNatDownInt h) z⟩

/-- **The operator `B` of the normalized Hochschild mixed complex is Connes' operator on
homology**: the composite `HH_n(A) → HC_n(A) → HH_{n+1}(A)` of `I` with the connecting map of
Connes' `SBI` sequence is `homologyB`. -/
theorem mixedComplexHomologyIso_hom_cyclicHomologyB_homologyMap_toCyclic_apply (n : ℕ) {i : ℤ}
    (h : n = i - 2) (h' : (n + 1 : ℕ) = i - 1) (x : (mixedComplex R A).complex.homology (i - 2)) :
    (mixedComplexHomologyIso R A (n + 1) h').hom ((mixedComplex R A).cyclicHomologyB i
        (HomologicalComplex.homologyMap (mixedComplex R A).toCyclic (i - 2) x)) =
      homologyB R A n ((mixedComplexHomologyIso R A n h).hom x) := by
  let M := mixedComplex R A
  obtain ⟨z, rfl⟩ := M.complex.moduleCat_homologyπ_surjective (i - 2) x
  have hz := ConcreteCategory.congr_hom
    (M.liftCycles_homologyπ_homologyMap_toCyclic_cyclicHomologyB (M.complex.iCycles (i - 2))
      (by simp)) z
  rw [HomologicalComplex.liftCycles_iCycles, Category.id_comp] at hz
  obtain ⟨w, hw, hw'⟩ := mixedComplexHomologyIso_hom_homologyπ R A n h z
  obtain ⟨y, hy, hy'⟩ := mixedComplexHomologyIso_hom_homologyπ R A (n + 1) h' _
  refine (congrArg _ hz).trans (hy.trans ?_)
  rw [hw]
  refine (homologyB_homologyπ_of_chain R A ?_).symm
  rw [hw', hy']
  -- the differentials of `M.complex` and `extendXIso` meet at the terms of the extension by zero,
  -- which are those of `M.complex` by definition (`mixedComplex_complex`)
  exact (congrArg _ <| congrArg _ <| ConcreteCategory.congr_hom
      (M.complex.liftCycles_i (M.complex.iCycles (i - 2) ≫ M.B (i - 2) (i - 1)) _ _ _) z).trans <|
    ConcreteCategory.congr_hom (mixedComplex_B_extendXIso_hom R A n h h')
      (M.complex.iCycles (i - 2) z)

/-- The normalized Hochschild mixed complex vanishes in negative degrees. -/
lemma isZero_mixedComplex_X_of_neg {i : ℤ} (hi : i < 0) :
    Limits.IsZero ((mixedComplex R A).complex.X i) := by
  rw [mixedComplex_complex]
  exact (chainComplex R A).isZero_extend_embeddingDownNatDownInt_X hi

/-- Cyclic homology in degree zero is Hochschild homology in degree zero. -/
@[no_expose]
noncomputable def cyclicHomologyZeroIso :
    (mixedComplex R A).cyclic.homology 0 ≅ (chainComplex R A).homology 0 :=
  have := (mixedComplex R A).isIso_homologyMap_toCyclic_zero fun _ ↦
    isZero_mixedComplex_X_of_neg R A
  (asIso (HomologicalComplex.homologyMap (mixedComplex R A).toCyclic 0)).symm ≪≫
    mixedComplexHomologyIso R A 0 rfl

/-- `cyclicHomologyZeroIso` is inverse to the map `I : HH_0(A) ⟶ HC_0(A)`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma homologyMap_toCyclic_cyclicHomologyZeroIso_hom :
    HomologicalComplex.homologyMap (mixedComplex R A).toCyclic 0 ≫ (cyclicHomologyZeroIso R A).hom =
      (mixedComplexHomologyIso R A 0 rfl).hom := by
  simp [cyclicHomologyZeroIso]

/-- The inverse of `cyclicHomologyZeroIso` is the map `I : HH_0(A) ⟶ HC_0(A)`, read through
`mixedComplexHomologyIso`. -/
@[simp]
lemma cyclicHomologyZeroIso_inv :
    (cyclicHomologyZeroIso R A).inv = (mixedComplexHomologyIso R A 0 rfl).inv ≫
      HomologicalComplex.homologyMap (mixedComplex R A).toCyclic 0 := by
  rw [Iso.eq_inv_comp, ← homologyMap_toCyclic_cyclicHomologyZeroIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

variable {R A} in
/-- The isomorphism `HC_0(A) ≅ HH_0(A)` is natural. -/
@[simp]
lemma cyclicHomologyZeroIso_hom_homologyMap_cyclicMap_apply {A' : Type v} [Ring A'] [Algebra R A']
    (f : A →ₐ[R] A') (x : (mixedComplex R A).cyclic.homology 0) :
    (cyclicHomologyZeroIso R A').hom
        (HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap f)) 0 x) =
      homologyMap f 0 ((cyclicHomologyZeroIso R A).hom x) := by
  obtain ⟨y, rfl⟩ := (cyclicHomologyZeroIso R A).toLinearEquiv.symm.surjective x
  have h := ConcreteCategory.congr_hom
    (congrArg (HomologicalComplex.homologyMap · 0) (MixedComplex.toCyclic_naturality
      (mixedComplexMap f))) ((mixedComplexHomologyIso R A 0 rfl).inv y)
  simp only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] at h
  simp [← h]

/-- The normalized Hochschild mixed complex of `R` over itself vanishes away from degree zero. -/
lemma isZero_mixedComplex_self_X {i : ℤ} (hi : i ≠ 0) :
    Limits.IsZero ((mixedComplex R R).complex.X i) := by
  rcases lt_or_ge i 0 with h | h
  · exact isZero_mixedComplex_X_of_neg R R h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [mixedComplex_complex]
    exact (isZero_chainComplex_self_X_succ R m).of_iso
      ((chainComplex R R).extendXIso _ (embeddingDownNatDownInt_f (m + 1)))

/-- The `b`-homology of the normalized Hochschild mixed complex of `R` over itself vanishes away
from degree zero. -/
lemma isZero_mixedComplex_self_homology {i : ℤ} (hi : i ≠ 0) :
    Limits.IsZero ((mixedComplex R R).complex.homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_mixedComplex_self_X R hi)

/-- The cyclic homology of `R` over itself vanishes in odd degrees: `HC_n(R/R) = 0` for odd `n`. -/
theorem isZero_mixedComplex_self_cyclic_homology_of_odd {n : ℤ} (hn : Odd n) :
    Limits.IsZero ((mixedComplex R R).cyclic.homology n) :=
  MixedComplex.isZero_cyclic_homology_of_isZero (fun _ ↦ isZero_mixedComplex_self_X R) fun i ↦ by
    obtain ⟨k, rfl⟩ := hn
    omega

end Homology

/-! ### Cyclic homology relative to an augmentation -/

section Relative

universe u

variable {k A : Type u} [CommRing k] [Ring A] [Algebra k A] (ε : A →ₐ[k] k) (q : ℤ)

/-- The cyclic homology of `k` is a direct summand of that of an augmented `k`-algebra. -/
@[reassoc (attr := simp)]
lemma homologyMap_cyclicMap_ofId_comp_homologyMap_cyclicMap_eq_id :
    HomologicalComplex.homologyMap
        (MixedComplex.cyclicMap (mixedComplexMap (Algebra.ofId k A))) q ≫
      HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap ε)) q = 𝟙 _ := by
  rw [← homologyMap_cyclicMap_mixedComplexMap_comp,
    Subsingleton.elim (ε.comp (Algebra.ofId k A)) (AlgHom.id k k), mixedComplexMap_id,
    MixedComplex.cyclicMap_id, HomologicalComplex.homologyMap_id]

/-- The cyclic homology over `k` of an augmented `k`-algebra `A` relative to the kernel of the
augmentation `ε`: the kernel of the map `HC_q(A) → HC_q(k)` induced by `ε`. As this map has a
section, the kernel is the homology of the fibre of `CC(A) → CC(k)`. -/
@[no_expose]
noncomputable def relativeCyclicHomology : Submodule k ((mixedComplex k A).cyclic.homology q) :=
  LinearMap.ker
    (HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap ε)) q).hom

variable {ε q} in
/-- A class is in relative cyclic homology if the augmentation sends it to zero. -/
@[simp]
lemma mem_relativeCyclicHomology_iff {x : (mixedComplex k A).cyclic.homology q} :
    x ∈ relativeCyclicHomology ε q ↔
      HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap ε)) q x = 0 :=
  Iff.rfl

/-- Relative cyclic homology is also the kernel of the endomorphism induced by the composite
`A → k → A`. -/
lemma relativeCyclicHomology_eq_ker : relativeCyclicHomology ε q =
    LinearMap.ker (HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap
      ((Algebra.ofId k A).comp ε))) q).hom := by
  have h := (ModuleCat.mono_iff_injective _).1
    (mono_of_mono_fac (homologyMap_cyclicMap_ofId_comp_homologyMap_cyclicMap_eq_id ε q))
  rw [homologyMap_cyclicMap_mixedComplexMap_comp, ModuleCat.hom_comp]
  exact (LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 h)).symm

end Relative

end normalizedHochschildChains

end TauCeti
