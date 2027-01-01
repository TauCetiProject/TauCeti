/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.NormCone
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ConfigurationComplex.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RepresentationTheory.Rep.Tensor.ShortExact

/-!
# Systems of configurations and their rotations

Let `G` act on `X`. A **configuration system** `S` on `X` is a choice of `G`-stable sets
`S.carrier n` of injective words `Fin n ↪ X`, closed under omitting and permuting entries. The
largest one, `⊤`, consists of all the injective words. For another example, see
`TauCeti.projectivizationGeneralPosition`, the tuples of points of a projective space in general
position.

The permutation representations `k[S.carrier (n + 1)]`, with the faces deleting one entry and with
the rotations `t (x₀, …, xₙ) = (xₙ, x₀, …, xₙ₋₁)`, form a precyclic object
`TauCeti.ConfigurationSystem.precyclic` in the representations of `G`. It has no degeneracies,
since repeating an entry of an injective word does not give an injective word. Its Hochschild
complex `(S, b)` is a subcomplex of the complex of ordered configurations of `X`.

If the empty word belongs to `S`, and finitely many words of `S` of the same length can always be
extended by a common first letter (`TauCeti.ConfigurationSystem.HasCommonExtensions`), then
prepending this letter contracts every given cycle, both for the alternating sum `b` of all the
faces and for the alternating sum `b'` of all the faces but the last. Therefore

* `(S, b')` is acyclic (`TauCeti.ConfigurationSystem.acyclic_barComplex`),
* `(S, b)` is a resolution of the trivial representation `k`
  (`TauCeti.ConfigurationSystem.quasiIso_εToSingle₀`), and
* the cone `TauCeti.PrecyclicObject.normCone` of the cyclic norm of `S`, truncated to positive
  degrees, is a resolution of `k` too (`TauCeti.ConfigurationSystem.quasiIso_normConeε`). Its term
  in degree `0` is `k[S.carrier 2]`, and the augmentation sends every pair of points to `1`.

## Main definitions

* `TauCeti.ConfigurationSystem G X`: systems of configurations.
* `TauCeti.ConfigurationSystem.reindex`, `TauCeti.ConfigurationSystem.reindexHom`: omitting and
  permuting entries, as a map of `G`-sets and of permutation representations.
* `TauCeti.ConfigurationSystem.precyclic k`: the precyclic object of a system.
* `TauCeti.ConfigurationSystem.toConfigurationComplex k`: the inclusion of the Hochschild complex
  of a system in the complex of ordered configurations.
* `TauCeti.ConfigurationSystem.εToSingle₀ k`, `TauCeti.ConfigurationSystem.normConeε k`: the
  augmentations.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.5.9 and Example VI.5.9.1.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra

namespace TauCeti

universe u v w

/-- A system of configurations in a `G`-set `X`: for every `n`, a `G`-stable set of injective words
of length `n` in `X`, such that omitting and permuting entries of a word of the system gives a word
of the system. -/
@[ext]
structure ConfigurationSystem (G : Type v) (X : Type w) [Group G] [MulAction G X] where
  /-- The words of length `n` of the system. -/
  carrier (n : ℕ) : SubMulAction G (Fin n ↪ X)
  /-- A word obtained from a word of the system by omitting and permuting entries belongs to the
  system. -/
  trans_mem {m n : ℕ} (e : Fin m ↪ Fin n) {x : Fin n ↪ X} (hx : x ∈ carrier n) :
    e.trans x ∈ carrier m

namespace ConfigurationSystem

section Precyclic

variable {G : Type v} {X : Type w} [Group G] [MulAction G X] (S : ConfigurationSystem G X)

/-- The system of all the injective words. -/
instance : Top (ConfigurationSystem G X) where
  top := { carrier _ := ⊤, trans_mem _ _ _ := trivial }

@[simp]
theorem top_carrier (n : ℕ) : (⊤ : ConfigurationSystem G X).carrier n = ⊤ := (rfl)

variable {S} {l m n : ℕ}

/-- Omitting and permuting the entries of the words of a system along an injection of index sets,
`x ↦ x ∘ e`, as a map of `G`-sets. -/
def reindex (S : ConfigurationSystem G X) (e : Fin m ↪ Fin n) : S.carrier n →[G] S.carrier m where
  toFun x := ⟨e.trans x, S.trans_mem e x.property⟩
  map_smul' _ _ := rfl

@[simp]
theorem coe_reindex (e : Fin m ↪ Fin n) (x : S.carrier n) :
    (S.reindex e x : Fin m ↪ X) = e.trans x :=
  (rfl)

/-- Omitting the entry `i` of a word of the system is the face of the word. -/
theorem coe_reindex_succAboveEmb (i : Fin (n + 1)) (x : S.carrier (n + 1)) :
    (S.reindex (Fin.succAboveEmb i) x : Fin n ↪ X) = configurationFace G X i x :=
  Function.Embedding.ext fun _ ↦ by simp

variable (k : Type u) [Ring k]

/-- Omitting and permuting the entries of the words of a system along an injection of index sets,
as a map of permutation representations. -/
def reindexHom (S : ConfigurationSystem G X) (e : Fin m ↪ Fin n) :
    Rep.ofMulAction k G (S.carrier n) ⟶ Rep.ofMulAction k G (S.carrier m) :=
  (S.reindex e).toRepRes (φ := MonoidHom.id G)

variable {k} in
@[simp]
theorem reindexHom_single (e : Fin m ↪ Fin n) (x : S.carrier n) (r : k) :
    (dsimp% only ((S.reindexHom k e).hom (single x r))) = single (S.reindex e x) r :=
  MulActionHom.toRepRes_hom_single _ _ _

@[simp]
theorem reindexHom_refl :
    S.reindexHom k (Function.Embedding.refl (Fin n)) = 𝟙 _ :=
  Rep.ofMulAction_hom_ext fun x ↦ by
    rw [reindexHom_single, Rep.id_apply]
    exact congrArg (single · 1) (Subtype.ext (Function.Embedding.ext fun _ ↦ rfl))

@[reassoc (attr := simp)]
theorem reindexHom_comp (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin m) :
    S.reindexHom k e ≫ S.reindexHom k f = S.reindexHom k (f.trans e) :=
  Rep.ofMulAction_hom_ext fun x ↦ by
    have h : S.reindex f (S.reindex e x) = S.reindex (f.trans e) x := by ext; simp
    simp [h]

/-- The trivial permutation of the entries. -/
private theorem of_reindexHom_one :
    End.of (S.reindexHom k (1 : Equiv.Perm (Fin n)).toEmbedding) = 1 :=
  End.ext <| by
    rw [End.one_asHom, Equiv.Perm.one_def, Equiv.refl_toEmbedding, reindexHom_refl]

/-- Iterating a permutation of the entries. -/
private theorem of_reindexHom_pow (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    End.of (S.reindexHom k σ.toEmbedding) ^ j = .of (S.reindexHom k (σ ^ j).toEmbedding) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, of_reindexHom_one]
  | succ j ih =>
    refine End.ext ?_
    rw [pow_succ, ih, End.mul_asHom, reindexHom_comp, pow_succ' σ, Equiv.Perm.mul_def,
      Equiv.trans_toEmbedding]

/-- **The precyclic object of a system of configurations.** Its term in degree `n` is the
permutation representation on the words of length `n + 1`, its faces delete an entry, and its cyclic
operator is the rotation `(x₀, …, xₙ) ↦ (xₙ, x₀, …, xₙ₋₁)`. -/
-- The body is exposed so that the terms are the permutation representations.
@[expose, implicit_reducible]
def precyclic (S : ConfigurationSystem G X) : PrecyclicObject (Rep k G) where
  obj n := Rep.ofMulAction k G (S.carrier (n + 1))
  δ i := S.reindexHom k (Fin.succAboveEmb i)
  t n := .of (S.reindexHom k (finRotate (n + 1)).symm.toEmbedding)
  δ_comp_δ {n i j} hij := by
    rw [reindexHom_comp, reindexHom_comp]
    congr 1
    ext c
    have h := Fin.succAbove_succAbove_succAbove_predAbove j.succ i c
    rw [Fin.succAbove_succ_of_le _ _ hij, Fin.predAbove_succ_of_le _ _ hij] at h
    simp [h]
  t_pow n := by
    rw [of_reindexHom_pow, ← Equiv.Perm.inv_def, inv_pow, Fin.finRotate_pow_self, inv_one,
      of_reindexHom_one]
  t_comp_δ_zero n := by
    rw [reindexHom_comp]
    congr 1
    ext c
    simp [Fin.finRotate_symm_succ, -finRotate_symm_apply]
  t_comp_δ_succ {n} i := by
    rw [reindexHom_comp, reindexHom_comp]
    congr 1
    ext c
    cases c using Fin.cases <;>
      simp [Fin.finRotate_symm_succ, Fin.finRotate_symm_zero, -finRotate_symm_apply]

@[simp]
theorem precyclic_δ (i : Fin (n + 2)) :
    (S.precyclic k).δ i = S.reindexHom k (Fin.succAboveEmb i) := rfl

@[simp]
theorem precyclic_t_asHom (n : ℕ) :
    ((S.precyclic k).t n).asHom = S.reindexHom k (finRotate (n + 1)).symm.toEmbedding := rfl

/-- The powers of the cyclic operator permute the entries of the words by the powers of the
rotation. -/
@[simp]
theorem precyclic_t_pow_asHom (n j : ℕ) :
    ((S.precyclic k).t n ^ j).asHom =
      S.reindexHom k ((finRotate (n + 1)).symm ^ j).toEmbedding :=
  congrArg End.asHom (of_reindexHom_pow k _ j)

/-- The rotation of a word: its entry at `i + 1` is the entry of the word at `i`, and its entry at
`0` is the last entry of the word. -/
theorem coe_reindex_finRotate_symm (x : S.carrier (n + 1)) :
    ⇑(S.reindex (finRotate (n + 1)).symm.toEmbedding x : Fin (n + 1) ↪ X) =
      Fin.cons ((x : Fin (n + 1) ↪ X) (Fin.last n)) fun i ↦ (x : Fin (n + 1) ↪ X) i.castSucc := by
  funext i
  cases i using Fin.cases <;>
    simp [Fin.finRotate_symm_succ, Fin.finRotate_symm_zero, -finRotate_symm_apply]

/-! ### The operators on words -/

section Operators

variable {k}

/-- The bar boundary of a chain is the alternating sum of all its faces but the last. -/
theorem barBoundary_hom_apply (c : MonoidAlgebra k (S.carrier (n + 2))) :
    ((S.precyclic k).barBoundary n).hom c =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        (S.reindexHom k (Fin.succAboveEmb i.castSucc)).hom c := by
  simp [PrecyclicObject.barBoundary_def, Rep.sum_hom, Rep.zsmul_hom,
    Representation.IntertwiningMap.sum_apply]

/-- The bar boundary of a word is the alternating sum of all its faces but the last. -/
@[simp]
theorem barBoundary_single (x : S.carrier (n + 2)) (r : k) :
    ((S.precyclic k).barBoundary n).hom (single x r) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        single (S.reindex (Fin.succAboveEmb i.castSucc) x) r := by
  simp only [barBoundary_hom_apply, reindexHom_single]

/-- The Hochschild boundary of a chain is the alternating sum of all its faces. -/
theorem hochschildBoundary_hom_apply (c : MonoidAlgebra k (S.carrier (n + 2))) :
    ((S.precyclic k).hochschildBoundary n).hom c =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (S.reindexHom k (Fin.succAboveEmb i)).hom c := by
  simp [PrecyclicObject.hochschildBoundary_def, Rep.sum_hom, Rep.zsmul_hom,
    Representation.IntertwiningMap.sum_apply]

/-- The Hochschild boundary of a word is the alternating sum of all its faces. -/
@[simp]
theorem hochschildBoundary_single (x : S.carrier (n + 2)) (r : k) :
    ((S.precyclic k).hochschildBoundary n).hom (single x r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • single (S.reindex (Fin.succAboveEmb i) x) r := by
  simp only [hochschildBoundary_hom_apply, reindexHom_single]

/-- The cyclic norm of a word is the signed sum of all its rotations. -/
@[simp]
theorem cyclicNorm_single (x : S.carrier (n + 1)) (r : k) :
    ((S.precyclic k).cyclicNorm n).asHom.hom (single x r) =
      ∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ n) ^ j •
        single (S.reindex ((finRotate (n + 1)).symm ^ j).toEmbedding x) r := by
  have hT (j : ℕ) : (S.precyclic k).cyclicOperator n ^ j =
      ((-1 : ℤ) ^ n) ^ j • (S.precyclic k).t n ^ j := by
    rw [← smul_pow]
    exact congrArg (· ^ j) (End.ext (by rw [PrecyclicObject.cyclicOperator_asHom, End.smul_asHom]))
  simp only [PrecyclicObject.cyclicNorm_def, hT, End.sum_asHom, End.smul_asHom,
    precyclic_t_pow_asHom, Rep.sum_hom, Rep.zsmul_hom, Representation.IntertwiningMap.sum_apply,
    Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (reindexHom_single _ x r)

end Operators

/-! ### The inclusion in the complex of ordered configurations -/

/-- The inclusion of the words of a system in all the injective words, as a map of permutation
representations. -/
def inclusionHom (S : ConfigurationSystem G X) (n : ℕ) :
    Rep.ofMulAction k G (S.carrier n) ⟶ Rep.ofMulAction k G (Fin n ↪ X) :=
  (S.carrier n).subtype.toRepRes (φ := MonoidHom.id G)

variable {k} in
@[simp]
theorem inclusionHom_single (x : S.carrier n) (r : k) :
    (dsimp% only ((S.inclusionHom k n).hom (single x r))) = single (x : Fin n ↪ X) r :=
  MulActionHom.toRepRes_hom_single _ _ _

instance : Mono (S.inclusionHom k n) :=
  (Rep.mono_iff_injective _).2 (MulActionHom.toRepRes_injective Subtype.val_injective)

/-- The inclusion commutes with the differentials. -/
@[reassoc]
theorem hochschildBoundary_comp_inclusionHom (n : ℕ) :
    (S.precyclic k).hochschildBoundary n ≫ S.inclusionHom k (n + 1) =
      S.inclusionHom k (n + 2) ≫ configurationDifferential k G X (n + 1) := by
  have hface (i : Fin (n + 2)) : S.reindexHom k (Fin.succAboveEmb i) ≫ S.inclusionHom k (n + 1) =
      S.inclusionHom k (n + 2) ≫ (configurationFace G X i).toRepRes (φ := MonoidHom.id G) :=
    Rep.ofMulAction_hom_ext fun x ↦ by
      have h : single (configurationFace G X i x) 1 =
          ((configurationFace G X i).toRepRes (k := k) (φ := MonoidHom.id G)).hom
            (single (x : Fin (n + 2) ↪ X) 1) :=
        (MulActionHom.toRepRes_hom_single (φ := MonoidHom.id G) _ _ _).symm
      simpa [-coe_reindex, coe_reindex_succAboveEmb] using h
  simp [PrecyclicObject.hochschildBoundary_def, configurationDifferential_def,
    Preadditive.sum_comp, Preadditive.comp_sum, hface]

/-- The Hochschild complex of a system of configurations in `X` is a subcomplex of the complex of
ordered configurations of `X`. -/
def toConfigurationComplex (S : ConfigurationSystem G X) :
    (S.precyclic k).hochschildComplex ⟶ configurationComplex k G X where
  f n := S.inclusionHom k (n + 1) ≫ eqToHom (configurationComplex_X k G X n).symm
  comm' := by
    rintro _ n rfl
    simp [hochschildBoundary_comp_inclusionHom_assoc]

@[simp]
theorem toConfigurationComplex_f (n : ℕ) :
    (S.toConfigurationComplex k).f n =
      S.inclusionHom k (n + 1) ≫ eqToHom (configurationComplex_X k G X n).symm :=
  (rfl)

instance : Mono (S.toConfigurationComplex k) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ by
    rw [toConfigurationComplex_f]
    infer_instance

/-- The Hochschild complex of the system of all the injective words is the complex of ordered
configurations. -/
instance isIso_toConfigurationComplex_top :
    IsIso ((⊤ : ConfigurationSystem G X).toConfigurationComplex k) := by
  have (n : ℕ) : Epi ((⊤ : ConfigurationSystem G X).inclusionHom k n) :=
    (Rep.epi_iff_surjective _).2
      (MulActionHom.toRepRes_surjective fun x ↦ ⟨⟨x, trivial⟩, rfl⟩)
  have (n : ℕ) : IsIso (((⊤ : ConfigurationSystem G X).toConfigurationComplex k).f n) := by
    rw [toConfigurationComplex_f]
    have := isIso_of_mono_of_epi ((⊤ : ConfigurationSystem G X).inclusionHom k (n + 1))
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

end Precyclic

/-! ### Extending by a common letter -/

section Extension

variable {G : Type v} {X : Type w} [Group G] [MulAction G X] (S : ConfigurationSystem G X)

/-- A system of configurations **has common extensions** if the empty word belongs to it, and if any
finitely many of its words of the same length can be extended in the system by one common first
letter. -/
class HasCommonExtensions : Prop where
  /-- The empty word belongs to the system. -/
  nonempty_carrier_zero : Nonempty (S.carrier 0)
  /-- Finitely many words of the same length can be extended by a common first letter. -/
  exists_forall_cons_mem {n : ℕ} (s : Finset (S.carrier n)) :
    ∃ a : X, ∀ x ∈ s, ∃ ha : a ∉ Set.range (x : Fin n ↪ X),
      Fin.Embedding.cons (x : Fin n ↪ X) ha ∈ S.carrier (n + 1)

/-- In an infinite set, finitely many injective words can be extended by a common letter. -/
instance [Infinite X] : HasCommonExtensions (⊤ : ConfigurationSystem G X) where
  nonempty_carrier_zero := ⟨⟨default, trivial⟩⟩
  exists_forall_cons_mem {n} s := by
    obtain ⟨a, ha⟩ := (s.finite_toSet.biUnion fun x _ ↦
      Set.finite_range (x : Fin n ↪ X)).exists_notMem
    exact ⟨a, fun x hx ↦ ⟨fun h ↦ ha (Set.mem_biUnion hx h), trivial⟩⟩

variable {S}

/-- A system with common extensions has words of every length. -/
instance nonempty_carrier [S.HasCommonExtensions] (n : ℕ) : Nonempty (S.carrier n) := by
  induction n with
  | zero => exact HasCommonExtensions.nonempty_carrier_zero
  | succ n ih =>
    obtain ⟨x⟩ := ih
    obtain ⟨a, ha⟩ := HasCommonExtensions.exists_forall_cons_mem {x}
    exact ⟨⟨_, (ha x (by simp)).choose_spec⟩⟩

variable (S) in
/-- Only infinite sets have systems of configurations with common extensions. -/
theorem infinite_of_hasCommonExtensions [S.HasCommonExtensions] : Infinite X := by
  by_contra h
  have := not_infinite_iff_finite.1 h
  have x := (Classical.arbitrary (S.carrier (Nat.card X + 1)) : Fin (Nat.card X + 1) ↪ X)
  simpa using Nat.card_le_card_of_injective x x.injective

variable {n : ℕ}

/-- The word `x` can be extended in the system by the first letter `a`. -/
private def CanPrepend (a : X) (x : S.carrier n) : Prop :=
  ∃ ha : a ∉ Set.range (x : Fin n ↪ X), Fin.Embedding.cons (x : Fin n ↪ X) ha ∈ S.carrier (n + 1)

/-- The word `a :: x`. -/
private def prepend {a : X} {x : S.carrier n} (h : CanPrepend a x) : S.carrier (n + 1) :=
  ⟨Fin.Embedding.cons (x : Fin n ↪ X) h.choose, h.choose_spec⟩

private theorem reindex_zero_prepend {a : X} {x : S.carrier n} (h : CanPrepend a x) :
    S.reindex (Fin.succAboveEmb 0) (prepend h) = x :=
  Subtype.ext ((coe_reindex_succAboveEmb _ _).trans (configurationFace_zero_cons _ h.choose))

private theorem CanPrepend.reindex {a : X} {x : S.carrier (n + 1)} (h : CanPrepend a x)
    (i : Fin (n + 1)) : CanPrepend a (S.reindex (Fin.succAboveEmb i) x) := by
  have hi := (S.reindex (Fin.succAboveEmb i.succ) (prepend h)).property
  rw [coe_reindex_succAboveEmb, prepend, configurationFace_succ_cons] at hi
  rw [CanPrepend, coe_reindex_succAboveEmb]
  exact ⟨_, hi⟩

private theorem reindex_succ_prepend {a : X} {x : S.carrier (n + 1)} (h : CanPrepend a x)
    (i : Fin (n + 1)) :
    S.reindex (Fin.succAboveEmb i.succ) (prepend h) = prepend (h.reindex i) := by
  refine Subtype.ext ?_
  rw [coe_reindex_succAboveEmb, prepend, configurationFace_succ_cons, prepend]
  congr 1
  exact (coe_reindex_succAboveEmb i x).symm

variable (S) in
variable (k : Type u) [Ring k] in
open scoped Classical in
/-- The cone on a point `a`: it extends the words by the first letter `a` where this is possible in
the system, and sends the other words to `0`. -/
private def cone (a : X) (n : ℕ) :
    MonoidAlgebra k (S.carrier n) →ₗ[k] MonoidAlgebra k (S.carrier (n + 1)) :=
  Finsupp.linearCombination k (fun x : S.carrier n ↦
      if h : CanPrepend a x then single (prepend h) 1 else 0) ∘ₗ
    (coeffLinearEquiv k).toLinearMap

variable {k : Type u} [Ring k]

private theorem cone_single {a : X} {x : S.carrier n} (h : CanPrepend a x) (r : k) :
    S.cone k a n (single x r) = single (prepend h) r := by
  simp [cone, h]

/-- Deleting the first letter undoes the cone. -/
private theorem reindexHom_zero_cone {a : X} {c : MonoidAlgebra k (S.carrier n)}
    (hc : c ∈ supported k k {x | CanPrepend a x}) :
    (S.reindexHom k (Fin.succAboveEmb 0)).hom (S.cone k a n c) = c := by
  rw [supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, rfl⟩ := hc
    rw [cone_single hx, reindexHom_single, reindex_zero_prepend]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, map_smul, ha]

/-- Deleting another letter commutes with the cone. -/
private theorem reindexHom_succ_cone {a : X} {c : MonoidAlgebra k (S.carrier (n + 1))}
    (hc : c ∈ supported k k {x | CanPrepend a x}) (i : Fin (n + 1)) :
    (S.reindexHom k (Fin.succAboveEmb i.succ)).hom (S.cone k a (n + 1) c) =
      S.cone k a n ((S.reindexHom k (Fin.succAboveEmb i)).hom c) := by
  rw [supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, rfl⟩ := hc
    rw [cone_single hx, reindexHom_single, reindexHom_single, cone_single (hx.reindex i),
      reindex_succ_prepend]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]

/-- The words of a combination can be extended by a common first letter. -/
private theorem exists_mem_supported_canPrepend [S.HasCommonExtensions]
    (c : MonoidAlgebra k (S.carrier n)) : ∃ a, c ∈ supported k k {x | CanPrepend a x} := by
  obtain ⟨a, ha⟩ := HasCommonExtensions.exists_forall_cons_mem c.coeff.support
  exact ⟨a, mem_supported.2 fun x hx ↦ ha x hx⟩

/-- For the alternating sum of all the faces but the last, the cone contracts cycles. -/
private theorem barBoundary_cone {a : X} {c : MonoidAlgebra k (S.carrier (n + 2))}
    (hc : c ∈ supported k k {x | CanPrepend a x}) :
    ((S.precyclic k).barBoundary (n + 1)).hom (S.cone k a (n + 2) c) =
      c - S.cone k a (n + 1) (((S.precyclic k).barBoundary n).hom c) := by
  rw [barBoundary_hom_apply, barBoundary_hom_apply, Fin.sum_univ_succ, Fin.castSucc_zero,
    reindexHom_zero_cone hc, map_sum]
  simp only [← Fin.succ_castSucc, reindexHom_succ_cone hc, map_zsmul, Fin.val_zero, pow_zero,
    one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- For the alternating sum of all the faces, the cone contracts cycles. -/
private theorem hochschildBoundary_cone {a : X} {c : MonoidAlgebra k (S.carrier (n + 2))}
    (hc : c ∈ supported k k {x | CanPrepend a x}) :
    ((S.precyclic k).hochschildBoundary (n + 1)).hom (S.cone k a (n + 2) c) =
      c - S.cone k a (n + 1) (((S.precyclic k).hochschildBoundary n).hom c) := by
  rw [hochschildBoundary_hom_apply, hochschildBoundary_hom_apply, Fin.sum_univ_succ,
    reindexHom_zero_cone hc, map_sum]
  simp only [reindexHom_succ_cone hc, map_zsmul, Fin.val_zero, pow_zero,
    one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

variable (S k)

/-- **The bar complex of a system with common extensions is acyclic**: the alternating sums of all
the faces but the last are exact in every degree, including degree `0`. -/
theorem acyclic_barComplex [S.HasCommonExtensions] : (S.precyclic k).barComplex.Acyclic := by
  intro n
  cases n with
  | zero =>
    refine ((S.precyclic k).barComplex.exactAt_iff' 1 0 0 (by simp) (by simp)).2 ?_
    refine (ShortComplex.exact_iff_epi _ (by simp)).2 ?_
    refine (Rep.epi_iff_surjective _).2 fun c ↦ ?_
    obtain ⟨a, ha⟩ := exists_mem_supported_canPrepend c
    refine ⟨S.cone k a 1 c, ?_⟩
    have h : (S.precyclic k).barComplex.d 1 0 = S.reindexHom k (Fin.succAboveEmb 0) := by
      simp [PrecyclicObject.barBoundary_def]
    -- the map of the short complex is this differential by definition
    exact (congrArg (fun f ↦ f.hom (S.cone k a 1 c)) h).trans (reindexHom_zero_cone ha)
  | succ n =>
    refine ChainComplex.of_exactAt_succ _ _ (S.precyclic k).barBoundary_comp_barBoundary n
      ((Rep.exact_iff_forall_exists _).2 fun c hc ↦ ?_)
    obtain ⟨a, ha⟩ := exists_mem_supported_canPrepend c
    exact ⟨S.cone k a (n + 2) c, by rw [barBoundary_cone ha, hc, map_zero, sub_zero]⟩

/-- The Hochschild complex of a system with common extensions is exact in positive degrees. -/
theorem hochschildComplex_exactAt_succ [S.HasCommonExtensions] (n : ℕ) :
    (S.precyclic k).hochschildComplex.ExactAt (n + 1) := by
  refine ChainComplex.of_exactAt_succ _ _
    (S.precyclic k).hochschildBoundary_comp_hochschildBoundary n
    ((Rep.exact_iff_forall_exists _).2 fun c hc ↦ ?_)
  obtain ⟨a, ha⟩ := exists_mem_supported_canPrepend c
  exact ⟨S.cone k a (n + 2) c, by rw [hochschildBoundary_cone ha, hc, map_zero, sub_zero]⟩

end Extension

/-! ### The augmentations -/

section Augmentation

variable (k : Type u) [Ring k] {G : Type v} [Group G] {X : Type u} [MulAction G X]
  (S : ConfigurationSystem G X) {m n : ℕ}

/-- Omitting and permuting entries preserves the coefficient sum. -/
@[reassoc (attr := simp)]
theorem reindexHom_comp_permutationAugmentation (e : Fin m ↪ Fin n) :
    S.reindexHom k e ≫ permutationAugmentation k G (S.carrier m) =
      permutationAugmentation k G (S.carrier n) :=
  MulActionHom.toRepRes_comp_permutationAugmentation _

/-- Including a system in all the injective words preserves the coefficient sum. -/
@[reassoc (attr := simp)]
theorem inclusionHom_comp_permutationAugmentation (n : ℕ) :
    S.inclusionHom k n ≫ permutationAugmentation k G (Fin n ↪ X) =
      permutationAugmentation k G (S.carrier n) :=
  MulActionHom.toRepRes_comp_permutationAugmentation _

/-- The coefficient sum of the words of length `1` vanishes on the Hochschild boundaries. -/
@[reassoc (attr := simp)]
theorem hochschildBoundary_zero_comp_permutationAugmentation :
    (S.precyclic k).hochschildBoundary 0 ≫ permutationAugmentation k G (S.carrier 1) = 0 := by
  simp [PrecyclicObject.hochschildBoundary_def, Fin.sum_univ_two, Preadditive.add_comp]

/-- The bar boundary on the words of length `2` deletes the first entry, so it preserves the
coefficient sum. -/
@[reassoc (attr := simp)]
theorem barBoundary_zero_comp_permutationAugmentation :
    (S.precyclic k).barBoundary 0 ≫ permutationAugmentation k G (S.carrier 1) =
      permutationAugmentation k G (S.carrier 2) := by
  simp [PrecyclicObject.barBoundary_def]

/-- The augmentation of a system of configurations, sending every point to `1`, as a chain map from
its Hochschild complex to `k` placed in degree `0`. -/
def εToSingle₀ :
    (S.precyclic k).hochschildComplex ⟶
      (ChainComplex.single₀ (Rep k G)).obj (Rep.trivial k G k) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨permutationAugmentation k G (S.carrier 1), by
    rw [PrecyclicObject.hochschildComplex_d, hochschildBoundary_zero_comp_permutationAugmentation]⟩

@[simp]
theorem εToSingle₀_f_zero :
    (S.εToSingle₀ k).f 0 = permutationAugmentation k G (S.carrier 1) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The augmentation of a system is the restriction of that of the complex of ordered
configurations. -/
@[reassoc (attr := simp)]
theorem toConfigurationComplex_comp_εToSingle₀ :
    S.toConfigurationComplex k ≫ configurationComplex.εToSingle₀ k G X = S.εToSingle₀ k := by
  refine HomologicalComplex.to_single_hom_ext ?_
  simp

variable {k S} in
/-- Up to the coefficient of the empty word, the last remaining face of a word of length `1` is the
coefficient sum. -/
private theorem reindexHom_carrier_zero (x₀ : S.carrier 0) (e : Fin 0 ↪ Fin 1)
    (c : MonoidAlgebra k (S.carrier 1)) :
    (S.reindexHom k e).hom c =
      single x₀ ((permutationAugmentation k G (S.carrier 1)).hom c) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, single_add]
  | single x r =>
    rw [reindexHom_single, permutationAugmentation_hom_single]
    exact congrArg (single · r) (Subtype.ext (Subsingleton.elim _ _))

/-- **A system of configurations with common extensions resolves `k`**: the augmentation is a
quasi-isomorphism from its Hochschild complex to `k` placed in degree `0`. -/
instance quasiIso_εToSingle₀ [S.HasCommonExtensions] : QuasiIso (S.εToSingle₀ k) := by
  rw [εToSingle₀]
  refine ChainComplex.quasiIso_toSingle₀Equiv_symm _ _ _ ?_ (S.hochschildComplex_exactAt_succ k)
  refine ChainComplex.of_exact_d_one_zero _ _
    (S.precyclic k).hochschildBoundary_comp_hochschildBoundary _
    (S.hochschildBoundary_zero_comp_permutationAugmentation k)
    ((Rep.exact_iff_forall_exists _).2 fun c hc ↦ ?_)
  obtain ⟨a, ha⟩ := exists_mem_supported_canPrepend c
  refine ⟨S.cone k a 1 c, ?_⟩
  -- deleting the only letter of the words of `c` gives the coefficient sum of `c`, which is `0`
  have h₁ : (S.reindexHom k (Fin.succAboveEmb (Fin.succ 0))).hom (S.cone k a 1 c) = 0 := by
    rw [reindexHom_succ_cone ha, reindexHom_carrier_zero (Classical.arbitrary _), hc, single_zero,
      map_zero]
  rw [hochschildBoundary_hom_apply, Fin.sum_univ_succ, Fin.sum_univ_one,
    reindexHom_zero_cone ha, h₁]
  simp

/-- The inclusion of the Hochschild complex of a system of configurations with common extensions in
the complex of ordered configurations is a quasi-isomorphism. -/
instance quasiIso_toConfigurationComplex [S.HasCommonExtensions] :
    QuasiIso (S.toConfigurationComplex k) := by
  have := S.infinite_of_hasCommonExtensions
  have : QuasiIso (S.toConfigurationComplex k ≫ configurationComplex.εToSingle₀ k G X) := by
    rw [toConfigurationComplex_comp_εToSingle₀]
    infer_instance
  exact quasiIso_of_comp_right _ (configurationComplex.εToSingle₀ k G X)

/-- The augmentation of the norm cone of a system of configurations, sending every pair of points
in degree `0` to `1`. -/
def normConeε :
    (S.precyclic k).normCone ⟶ (ChainComplex.single₀ (Rep k G)).obj (Rep.trivial k G k) :=
  (S.precyclic k).normConeToHochschild ≫ S.εToSingle₀ k

/-- The augmentation of the norm cone is the map to the Hochschild complex followed by the
augmentation of the Hochschild complex. -/
theorem normConeε_def :
    S.normConeε k = (S.precyclic k).normConeToHochschild ≫ S.εToSingle₀ k :=
  (rfl)

/-- In degree `0`, where the norm cone is `k[S.carrier 2]`, its augmentation is the coefficient
sum. -/
@[reassoc (attr := simp)]
theorem normConeInBar_zero_normConeε :
    (S.precyclic k).normConeInBar 0 ≫ (S.normConeε k).f 0 =
      permutationAugmentation k G (S.carrier 2) := by
  simp [normConeε_def]

/-- **The norm cone of a system of configurations with common extensions resolves `k`**: its
augmentation is a quasi-isomorphism to `k` placed in degree `0`. -/
instance quasiIso_normConeε [S.HasCommonExtensions] : QuasiIso (S.normConeε k) := by
  have := (S.precyclic k).quasiIso_normConeToHochschild (S.acyclic_barComplex k)
  rw [normConeε_def]
  infer_instance

end Augmentation

end ConfigurationSystem

end TauCeti
