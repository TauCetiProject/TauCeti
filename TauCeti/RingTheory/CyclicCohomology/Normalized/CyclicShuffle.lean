/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.SignedShuffle.Cyclic
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Word
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic.Module
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.ContractNth

/-!
# The cyclic shuffle product on normalized Hochschild chains

Let `f : A → C` and `g : A' → C` be maps of `k`-algebras whose images commute. The shuffle product
of normalized Hochschild chains, with values in the chains of `C`, is
```text
sh (a ⊗ u, a' ⊗ v) = ∑ ± (f a * g a') ⊗ w,
```
over the shuffles `w` of the images of `u` and `v`. The Hochschild boundary `b` is a derivation for
it, but Connes' boundary `B` is not. The failure is corrected by the cyclic shuffle product `sh'`,
which raises the degree by two:
```text
sh' (a ⊗ u, a' ⊗ v) = (-1) ^ p ∑ ± 1 ⊗ w,
```
over the cyclic shuffles `w` of the images of `a ⊗ u` and `a' ⊗ v`, in which `f a` comes before
`g a'`. Here `p` is the degree of `a ⊗ u`, and `±` is the sign of `w` in `List.cyclicShuffleSum`.
On normalized chains, the boundary of `sh'` is the difference of the two ways of composing `sh` and
`B`, and the compositions of `sh'` and `B` vanish. Thus `sh + u sh'` strictly commutes with the
differentials `b + u B` of the negative cyclic complexes: comparing the coefficients of `1`, `u` and
`u²` in `(b + u B) (sh + u sh') = (sh + u sh') (b + u B)` gives `b_shuffle`, `b_cyclicShuffle`, and
the equations `B_cyclicShuffle`, `cyclicShuffle_B_left` and `cyclicShuffle_B_right`.

The two inclusions of `A` and `A'` into `A ⊗[k] A'` give the external products. If `A` is
commutative, then the identity of `A` in place of both maps gives the internal products.

## Main definitions

* `TauCeti.normalizedHochschildChains.shuffle`: the shuffle product.
* `TauCeti.normalizedHochschildChains.cyclicShuffle`: the cyclic shuffle product.

## Main statements

* `TauCeti.normalizedHochschildChains.b_shuffle`: the Hochschild boundary is a signed derivation for
  the shuffle product.
* `TauCeti.normalizedHochschildChains.b_cyclicShuffle`: the boundary of the cyclic shuffle product.
* `TauCeti.normalizedHochschildChains.map_shuffle`,
  `TauCeti.normalizedHochschildChains.shuffle_map_map`, and the same for `cyclicShuffle`:
  functoriality. In particular, the internal products of a commutative algebra are the external
  ones followed by the multiplication.
* `TauCeti.normalizedHochschildChains.B_shuffle_of_bPred_eq_zero`: on cycles, Connes' boundary is a
  signed derivation for the shuffle product, up to the boundary of the cyclic shuffle product.

## Implementation notes

The products are indexed by the degrees of the factors and by an independent degree of the values.
They are zero if the degrees do not match, as are words of the wrong length. This avoids casts
between chains of equal degrees, and the identities hold in all degrees.

The sums over shuffles are those of `TauCeti.Data.List.SignedShuffle.Cyclic`. To see that they are
multilinear in the entries, they are first taken over words of variables, with values in multilinear
maps. The shuffle map `TauCeti.hochschildShuffle` of the unnormalized Hochschild complexes, with
values in the chains of the tensor product, is defined by the shuffle map of simplicial sets.

## References

* J.-L. Loday, *Cyclic Homology*, §§4.2 and 4.3.
* E. Getzler, J. D. S. Jones, *A∞-algebras and the cyclic bar complex*, Illinois J. Math. 34 (1990).
-/

public section

noncomputable section

namespace TauCeti

open List

namespace normalizedHochschildChains

section Product

variable {k A A' C : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] [Ring C]
  [Algebra k C] (f : A →ₐ[k] C) (g : A' →ₐ[k] C)

/-! ### Bilinear maps given by sums over words of variables -/

/-- The word of variables with the entries of positive index of the first tuple. -/
private def varL (p q : ℕ) : List (Fin (p + 1) ⊕ Fin (q + 1)) := ofFn fun i : Fin p ↦ .inl i.succ

/-- The word of variables with the entries of positive index of the second tuple. -/
private def varR (p q : ℕ) : List (Fin (p + 1) ⊕ Fin (q + 1)) := ofFn fun i : Fin q ↦ .inr i.succ

private theorem nodup_of_perm {p q : ℕ} {w : List (Fin (p + 1) ⊕ Fin (q + 1))}
    (hw : w ~ .inl 0 :: varL p q ++ .inr 0 :: varR p q) : w.Nodup := by
  rw [hw.nodup_iff, varL, varR,
    show Sum.inl 0 :: ofFn (fun i : Fin p ↦ (.inl i.succ : Fin (p + 1) ⊕ Fin (q + 1))) =
      ofFn Sum.inl from (ofFn_succ ..).symm,
    show Sum.inr 0 :: ofFn (fun i : Fin q ↦ (.inr i.succ : Fin (p + 1) ⊕ Fin (q + 1))) =
      ofFn Sum.inr from (ofFn_succ ..).symm]
  exact nodup_ofFn_append_ofFn.2 (by simpa using Function.injective_id)

private theorem mem_of_perm {p q : ℕ} {w : List (Fin (p + 1) ⊕ Fin (q + 1))}
    (hw : w ~ .inl 0 :: varL p q ++ .inr 0 :: varR p q) (i) : i ∈ w := by
  rw [hw.mem_iff]
  rcases i with i | i <;> cases i using Fin.cases <;> simp [varL, varR, mem_ofFn']

/-- A multilinear map in the entries of two tuples, after applying `f` and `g` to the entries, as a
multilinear map in the first tuple with values in multilinear maps in the second one. -/
private def compVars {M : Type*} [AddCommGroup M] [Module k M] {p q : ℕ}
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin (p + 1) ⊕ Fin (q + 1) ↦ C) M) :
    MultilinearMap (RingHom.id k) (fun _ : Fin (p + 1) ↦ A)
      (MultilinearMap (RingHom.id k) (fun _ : Fin (q + 1) ↦ A') M) :=
  ((MultilinearMap.compLinearMapₗ fun _ ↦ g.toLinearMap).compMultilinearMap
    Φ.currySum).compLinearMap fun _ ↦ f.toLinearMap

private theorem compVars_apply {M : Type*} [AddCommGroup M] [Module k M] {p q : ℕ}
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin (p + 1) ⊕ Fin (q + 1) ↦ C) M)
    (a : Fin (p + 1) → A) (b : Fin (q + 1) → A') :
    compVars f g Φ a b = Φ (Sum.elim (f ∘ a) (g ∘ b)) := by
  simp [compVars, Function.comp_def]

/-- The bilinear map on normalized chains given by a multilinear map in the entries of two tuples,
after applying `f` and `g` to the entries. -/
private def liftVars {M : Type*} [AddCommGroup M] [Module k M] {p q : ℕ}
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin (p + 1) ⊕ Fin (q + 1) ↦ C) M)
    (hΦ : ∀ c, 1 ∈ (varL p q ++ varR p q).map c → Φ c = 0) :
    normalizedHochschildChains k A p →ₗ[k] normalizedHochschildChains k A' q →ₗ[k] M :=
  lift₂ (compVars f g Φ)
    (fun a i hi ha ↦ MultilinearMap.ext fun b ↦ by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
      rw [compVars_apply, zero_apply]
      exact hΦ _ (mem_map.2 ⟨.inl i.succ, by simp [varL, mem_ofFn'], by simp [ha]⟩))
    fun a b i hi hb ↦ by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
      rw [compVars_apply]
      exact hΦ _ (mem_map.2 ⟨.inr i.succ, by simp [varR, mem_ofFn'], by simp [hb]⟩)

private theorem exists_liftVars_word (u : List A) (v : List A') (a : A) (b : A') (M : Type*)
    [AddCommGroup M] [Module k M] : ∃ c : Fin (u.length + 1) ⊕ Fin (v.length + 1) → C,
      c (.inl 0) = f a ∧ (varL u.length v.length).map c = u.map f ∧
      c (.inr 0) = g b ∧ (varR u.length v.length).map c = v.map g ∧
      ∀ (Φ : MultilinearMap (RingHom.id k)
          (fun _ : Fin (u.length + 1) ⊕ Fin (v.length + 1) ↦ C) M) (hΦ),
        liftVars f g Φ hΦ (word k A u.length (a :: u)) (word k A' v.length (b :: v)) = Φ c := by
  refine ⟨Sum.elim (f ∘ Fin.cons a u.get) (g ∘ Fin.cons b v.get), by simp, ?_, by simp, ?_,
    fun Φ hΦ ↦ ?_⟩
  · rw [varL, map_ofFn]
    conv_rhs => rw [← ofFn_get u, map_ofFn]
    exact congrArg ofFn (funext fun i ↦ by simp)
  · rw [varR, map_ofFn]
    conv_rhs => rw [← ofFn_get v, map_ofFn]
    exact congrArg ofFn (funext fun i ↦ by simp)
  · have hu := word_cons_ofFn k A a u.get
    have hv := word_cons_ofFn k A' b v.get
    rw [ofFn_get] at hu hv
    rw [hu, hv, liftVars, lift₂_tensor_tensor, compVars_apply]

private theorem evalList_compContractNth (n : ℕ) (c d : C) (w : List C) :
    ((tensor k C n).compContractNth 0).evalList (c :: d :: w) = word k C n (c * d :: w) := by
  by_cases hn : w.length = n
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    rw [← ofFn_cons, ← ofFn_cons, MultilinearMap.evalList_ofFn, word_cons_ofFn,
      MultilinearMap.compContractNth_apply, Fin.castSucc_zero, Fin.contractNth_zero_cons,
      Fin.cons_zero, Fin.tail_cons]
  · rw [MultilinearMap.evalList_of_length_ne _ (by simpa using hn),
      word_eq_zero_of_length_ne k C (by simpa using hn)]

private theorem evalList_curryLeft_tensor (n : ℕ) (w : List C) :
    ((tensor k C (n + 1)).curryLeft 1).evalList w = word k C (n + 1) (1 :: w) := by
  by_cases hn : w.length = n + 1
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    rw [MultilinearMap.evalList_ofFn, word_cons_ofFn, MultilinearMap.curryLeft_apply]
  · rw [MultilinearMap.evalList_of_length_ne _ hn,
      word_eq_zero_of_length_ne k C (by simpa using hn)]

/-! ### The shuffle product -/

private theorem shuffleVars_apply (p q n : ℕ) (c : Fin (p + 1) ⊕ Fin (q + 1) → C) :
    shuffleSum (varL p q) (varR p q)
      (fun w ↦ ((tensor k C n).compContractNth 0).domDomCongrList (.inl 0 :: .inr 0 :: w)) c =
    shuffleSum ((varL p q).map c) ((varR p q).map c)
      (fun w ↦ word k C n (c (.inl 0) * c (.inr 0) :: w)) := by
  have h := map_shuffleSum (FunLike.evalAddMonoidHom
    (MultilinearMap (RingHom.id k) (fun _ ↦ C) (normalizedHochschildChains k C n)) c)
    (varL p q) (varR p q) fun w ↦
      ((tensor k C n).compContractNth 0).domDomCongrList (.inl 0 :: .inr 0 :: w)
  simp only [FunLike.evalAddMonoidHom_apply] at h
  rw [shuffleSum_map, h]
  refine shuffleSum_congr fun w hw ↦ ?_
  have hw' : Sum.inl 0 :: Sum.inr 0 :: w ~ .inl 0 :: varL p q ++ .inr 0 :: varR p q :=
    ((hw.cons _).trans perm_middle.symm).cons _
  exact (MultilinearMap.domDomCongrList_apply _ (nodup_of_perm hw') (mem_of_perm hw') c).trans
    (evalList_compContractNth n _ _ _)

/-- **The shuffle product of normalized Hochschild chains**, for algebra maps `f : A → C` and
`g : A' → C`. On tensors, it is the signed sum of the tensors `(f a * g a') ⊗ w`, where `a` and `a'`
are the initial entries and `w` is a shuffle of the images of the other entries. It is zero unless
`p + q = n`. -/
def shuffle (p q n : ℕ) : normalizedHochschildChains k A p →ₗ[k]
    normalizedHochschildChains k A' q →ₗ[k] normalizedHochschildChains k C n :=
  liftVars f g (shuffleSum (varL p q) (varR p q)
      fun w ↦ ((tensor k C n).compContractNth 0).domDomCongrList (.inl 0 :: .inr 0 :: w)) fun c hc ↦
    (shuffleVars_apply p q n c).trans <| (shuffleSum_congr fun _ hw ↦
      word_cons_eq_zero_of_one_mem k C _ (hw.mem_iff.2 (by rwa [← map_append]))).trans
        (shuffleSum_zero _ _)

/-- The shuffle product of two words. -/
theorem shuffle_word {p q : ℕ} (n : ℕ) {u : List A} {v : List A'} (hu : u.length = p)
    (hv : v.length = q) (a : A) (b : A') :
    shuffle f g p q n (word k A p (a :: u)) (word k A' q (b :: v)) =
      shuffleSum (u.map f) (v.map g) (fun w ↦ word k C n (f a * g b :: w)) := by
  subst hu hv
  obtain ⟨c, ha, hu, hb, hv, h⟩ :=
    exists_liftVars_word (k := k) f g u v a b (normalizedHochschildChains k C n)
  rw [shuffle, h, shuffleVars_apply, ha, hu, hb, hv]

/-- An integer multiple of a bilinear map, evaluated at two chains. -/
private theorem zsmul_apply_apply {M : Type*} [AddCommGroup M] [Module k M] {p q : ℕ} (n : ℤ)
    (φ : normalizedHochschildChains k A p →ₗ[k] normalizedHochschildChains k A' q →ₗ[k] M)
    (x : normalizedHochschildChains k A p) (y : normalizedHochschildChains k A' q) :
    (n • φ) x y = n • φ x y := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply]

/-- An identity of bilinear maps on normalized chains holds if it holds for pairs of words of the
appropriate lengths. -/
private theorem eq_add_zsmul_of_word {M : Type*} [AddCommGroup M] [Module k M] {p q : ℕ}
    (φ ψ χ : normalizedHochschildChains k A p →ₗ[k] normalizedHochschildChains k A' q →ₗ[k] M)
    (n : ℤ) (h : ∀ (a : A) (u : List A) (b : A') (v : List A'), u.length = p → v.length = q →
      φ (word k A p (a :: u)) (word k A' q (b :: v)) =
        ψ (word k A p (a :: u)) (word k A' q (b :: v)) +
          n • χ (word k A p (a :: u)) (word k A' q (b :: v)))
    (x : normalizedHochschildChains k A p) (y : normalizedHochschildChains k A' q) :
    φ x y = ψ x y + n • χ x y := by
  have H : φ = ψ + n • χ := hom_ext₂ fun a b ↦ by
    rw [tensor_eq_word, tensor_eq_word]; exact h _ _ _ _ (by simp) (by simp)
  rw [H, LinearMap.add_apply, LinearMap.add_apply, zsmul_apply_apply]

/-- A bilinear map on normalized chains vanishes if it vanishes on pairs of words of the appropriate
lengths. -/
private theorem eq_zero_of_word {M : Type*} [AddCommGroup M] [Module k M] {p q : ℕ}
    (φ : normalizedHochschildChains k A p →ₗ[k] normalizedHochschildChains k A' q →ₗ[k] M)
    (h : ∀ (a : A) (u : List A) (b : A') (v : List A'), u.length = p → v.length = q →
      φ (word k A p (a :: u)) (word k A' q (b :: v)) = 0)
    (x : normalizedHochschildChains k A p) (y : normalizedHochschildChains k A' q) : φ x y = 0 := by
  simpa using eq_add_zsmul_of_word φ 0 0 0 (fun a u b v hu hv ↦ by simpa using h a u b v hu hv) x y

/-- A linear map applied to the Hochschild boundary of a word, in terms of its values at words. -/
private theorem map_bPred_word {M : Type*} [AddCommGroup M] [Module k M] {p : ℕ}
    (φ : normalizedHochschildChains k A (p - 1) →ₗ[k] M) {L : C → List C → M}
    (h : ∀ d t, t.length = p - 1 → φ (word k A (p - 1) (d :: t)) = L (f d) (t.map f)) (a : A)
    {u : List A} (hu : u.length = p) :
    φ (bPred k A p (word k A p (a :: u))) = hochschildSum (f a) (u.map f) L := by
  rw [bPred_word k A a hu, map_hochschildSum, hochschildSum_map f f (map_mul f) (map_mul f)
    (map_mul f)]
  exact hochschildSum_congr fun d t ht ↦ h d t (by omega)

/-- A linear map applied to Connes' boundary of a word, in terms of its values at words. -/
private theorem map_B_word {M : Type*} [AddCommGroup M] [Module k M] {p : ℕ}
    (φ : normalizedHochschildChains k A (p + 1) →ₗ[k] M) {L : List C → M}
    (h : ∀ t, t.length = p + 1 → φ (word k A (p + 1) (1 :: t)) = L (t.map f)) (a : A)
    {u : List A} (hu : u.length = p) :
    φ (B k A p (word k A p (a :: u))) = cyclicSum (f a) (u.map f) L := by
  rw [B_word, map_cyclicSum, cyclicSum_map]
  refine cyclicSum_congr fun s r hs ↦ h _ ?_
  rw [← hu, ← hs]; simp; omega

private theorem commute_of_mem (hfg : ∀ a b, Commute (f a) (g b)) (u : List A) (v : List A') :
    ∀ x ∈ u.map f, ∀ y ∈ v.map g, Commute x y := by
  simp [hfg]

/-- The shuffle product of chains of degrees `p` and `q` has degree `p + q`. -/
theorem shuffle_eq_zero_of_add_ne {p q n : ℕ} (h : p + q ≠ n) (x : normalizedHochschildChains k A p)
    (y : normalizedHochschildChains k A' q) : shuffle f g p q n x y = 0 := by
  refine eq_zero_of_word _ (fun a u b v hu hv ↦ ?_) x y
  rw [shuffle_word f g n hu hv, ← shuffleSum_zero (u.map f) (v.map g)]
  refine shuffleSum_congr fun w hw ↦ word_eq_zero_of_length_ne k C ?_
  have hl := hw.length_eq
  simp [hu, hv] at hl ⊢; omega

/-- **The Hochschild boundary is a signed derivation for the shuffle product**, if the images of `f`
and `g` commute. -/
theorem b_shuffle (hfg : ∀ a b, Commute (f a) (g b)) {p q : ℕ} (n : ℕ)
    (x : normalizedHochschildChains k A p) (y : normalizedHochschildChains k A' q) :
    b k C n (shuffle f g p q (n + 1) x y) = shuffle f g (p - 1) q n (bPred k A p x) y +
      (-1 : ℤ) ^ p • shuffle f g p (q - 1) n x (bPred k A' q y) := by
  have h := eq_add_zsmul_of_word ((shuffle f g p q (n + 1)).compr₂ (b k C n))
    ((shuffle f g (p - 1) q n).comp (bPred k A p)) ((shuffle f g p (q - 1) n).compl₂ (bPred k A' q))
    ((-1) ^ p) (fun a u b v hu hv ↦ ?_) x y
  · simpa only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply] using h
  have h₁ := map_bPred_word f ((shuffle f g (p - 1) q n).flip (word k A' q (b :: v)))
    (L := fun d t ↦ shuffleSum t (v.map g) fun w ↦ word k C n (d * g b :: w))
    (fun d t ht ↦ by rw [LinearMap.flip_apply]; exact shuffle_word f g n ht hv d b) a hu
  have h₂ := map_bPred_word g (shuffle f g p (q - 1) n (word k A p (a :: u)))
    (L := fun d t ↦ shuffleSum (u.map f) t fun w ↦ word k C n (f a * d :: w))
    (fun d t ht ↦ shuffle_word f g n hu ht a d) b hv
  rw [LinearMap.flip_apply] at h₁
  rw [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, h₁, h₂,
    shuffle_word f g _ hu hv, map_shuffleSum]
  simp only [b_word]
  rw [shuffleSum_hochschildSum (commute_of_mem f g hfg u (b :: v))
    (commute_of_mem f g hfg [a] v (f a) (by simp)), length_map, hu]

/-! ### The cyclic shuffle product -/

private theorem cyclicShuffleVars_apply (p q n : ℕ) (c : Fin (p + 1) ⊕ Fin (q + 1) → C) :
    cyclicShuffleSum (.inl 0) (varL p q) (.inr 0) (varR p q)
      ((tensor k C (n + 1)).curryLeft 1).domDomCongrList c =
    cyclicShuffleSum (c (.inl 0)) ((varL p q).map c) (c (.inr 0)) ((varR p q).map c)
      (fun w ↦ word k C (n + 1) (1 :: w)) := by
  have h := map_cyclicShuffleSum (FunLike.evalAddMonoidHom
    (MultilinearMap (RingHom.id k) (fun _ ↦ C) (normalizedHochschildChains k C (n + 1))) c)
    (.inl 0) (varL p q) (.inr 0) (varR p q) ((tensor k C (n + 1)).curryLeft 1).domDomCongrList
  simp only [FunLike.evalAddMonoidHom_apply] at h
  rw [cyclicShuffleSum_map, h]
  refine cyclicShuffleSum_congr fun w hw ↦ ?_
  exact (MultilinearMap.domDomCongrList_apply _ (nodup_of_perm hw) (mem_of_perm hw) c).trans
    (evalList_curryLeft_tensor n _)

private theorem cyclicShuffleSum_word_eq_zero {a b : C} {u v : List C} (n : ℕ)
    (h : 1 ∈ a :: u ++ b :: v) :
    cyclicShuffleSum a u b v (fun w ↦ word k C n (1 :: w)) = 0 :=
  (cyclicShuffleSum_congr fun _ hw ↦ word_cons_eq_zero_of_one_mem k C _ (hw.mem_iff.2 h)).trans
    (cyclicShuffleSum_zero a u b v)

/-- The cyclic shuffle product without its sign. -/
private def cyclicShuffleAux (p q n : ℕ) : normalizedHochschildChains k A p →ₗ[k]
    normalizedHochschildChains k A' q →ₗ[k] normalizedHochschildChains k C (n + 1) :=
  liftVars f g (cyclicShuffleSum (.inl 0) (varL p q) (.inr 0) (varR p q)
      ((tensor k C (n + 1)).curryLeft 1).domDomCongrList) fun c hc ↦
    (cyclicShuffleVars_apply p q n c).trans <| cyclicShuffleSum_word_eq_zero _ <| by
      rw [map_append] at hc
      exact (((sublist_cons_self _ _).append (sublist_cons_self _ _)).subset hc)

private theorem cyclicShuffleAux_word {p q : ℕ} (n : ℕ) {u : List A} {v : List A'}
    (hu : u.length = p) (hv : v.length = q) (a : A) (b : A') :
    cyclicShuffleAux f g p q n (word k A p (a :: u)) (word k A' q (b :: v)) =
      cyclicShuffleSum (f a) (u.map f) (g b) (v.map g) (fun w ↦ word k C (n + 1) (1 :: w)) := by
  subst hu hv
  obtain ⟨c, ha, hu, hb, hv, h⟩ :=
    exists_liftVars_word (k := k) f g u v a b (normalizedHochschildChains k C (n + 1))
  rw [cyclicShuffleAux, h, cyclicShuffleVars_apply, ha, hu, hb, hv]

/-- **The cyclic shuffle product of normalized Hochschild chains**, for algebra maps `f : A → C` and
`g : A' → C`. On tensors, it is `(-1) ^ p` times the signed sum `List.cyclicShuffleSum` of the
tensors `1 ⊗ w`, where `w` is a cyclic shuffle of the images of the entries of the two tensors: a
shuffle of a rotation of each, in which the image of the first initial entry comes before the image
of the second one. It is zero unless `p + q + 1 = n`. -/
def cyclicShuffle (p q n : ℕ) : normalizedHochschildChains k A p →ₗ[k]
    normalizedHochschildChains k A' q →ₗ[k] normalizedHochschildChains k C (n + 1) :=
  (-1 : ℤ) ^ p • cyclicShuffleAux f g p q n

/-- The cyclic shuffle product of two words. -/
theorem cyclicShuffle_word {p q : ℕ} (n : ℕ) {u : List A} {v : List A'} (hu : u.length = p)
    (hv : v.length = q) (a : A) (b : A') :
    cyclicShuffle f g p q n (word k A p (a :: u)) (word k A' q (b :: v)) =
      (-1 : ℤ) ^ p • cyclicShuffleSum (f a) (u.map f) (g b) (v.map g)
        (fun w ↦ word k C (n + 1) (1 :: w)) := by
  rw [← cyclicShuffleAux_word f g n hu hv, cyclicShuffle, zsmul_apply_apply]

/-- The cyclic shuffle product of chains of degrees `p` and `q` has degree `p + q + 2`. -/
theorem cyclicShuffle_eq_zero_of_add_ne {p q n : ℕ} (h : p + q + 1 ≠ n)
    (x : normalizedHochschildChains k A p) (y : normalizedHochschildChains k A' q) :
    cyclicShuffle f g p q n x y = 0 := by
  refine eq_zero_of_word _ (fun a u b v hu hv ↦ ?_) x y
  rw [cyclicShuffle_word f g n hu hv, cyclicShuffleSum_congr (G := fun _ ↦ 0) fun w hw ↦ ?_,
    cyclicShuffleSum_zero, zsmul_zero]
  have hl := hw.length_eq
  exact word_eq_zero_of_length_ne k C (by simp [hu, hv] at hl ⊢; omega)

/-- Connes' boundary vanishes on cyclic shuffle products. -/
@[simp]
theorem B_cyclicShuffle {p q : ℕ} (n : ℕ) (x : normalizedHochschildChains k A p)
    (y : normalizedHochschildChains k A' q) :
    B k C (n + 1) (cyclicShuffle f g p q n x y) = 0 := by
  rw [← LinearMap.compr₂_apply (cyclicShuffle f g p q n)]
  refine eq_zero_of_word _ (fun a u b v hu hv ↦ ?_) x y
  rw [LinearMap.compr₂_apply, cyclicShuffle_word f g n hu hv, map_zsmul, map_cyclicShuffleSum,
    cyclicShuffleSum_congr (G := fun _ ↦ 0) fun w _ ↦ ?_, cyclicShuffleSum_zero, zsmul_zero]
  rw [B_word, ← cyclicSum_zero 1 w]
  exact cyclicSum_congr fun s r _ ↦ word_cons_eq_zero_of_one_mem k C _ (by simp)

/-- The cyclic shuffle product vanishes if the first factor is in the image of Connes' boundary. -/
@[simp]
theorem cyclicShuffle_B_left {p q : ℕ} (n : ℕ) (x : normalizedHochschildChains k A p)
    (y : normalizedHochschildChains k A' q) :
    cyclicShuffle f g (p + 1) q n (B k A p x) y = 0 := by
  rw [← LinearMap.comp_apply (cyclicShuffle f g (p + 1) q n)]
  refine eq_zero_of_word _ (fun a u b v hu hv ↦ ?_) x y
  rw [LinearMap.comp_apply, ← LinearMap.flip_apply (cyclicShuffle f g (p + 1) q n)]
  refine (map_B_word f ((cyclicShuffle f g (p + 1) q n).flip (word k A' q (b :: v)))
    (L := fun _ ↦ 0) (fun t ht ↦ ?_) a hu).trans (cyclicSum_zero _ _)
  rw [LinearMap.flip_apply, cyclicShuffle_word f g n ht hv,
    cyclicShuffleSum_word_eq_zero _ (by simp), zsmul_zero]

/-- The cyclic shuffle product vanishes if the second factor is in the image of Connes' boundary. -/
@[simp]
theorem cyclicShuffle_B_right {p q : ℕ} (n : ℕ) (x : normalizedHochschildChains k A p)
    (y : normalizedHochschildChains k A' q) :
    cyclicShuffle f g p (q + 1) n x (B k A' q y) = 0 := by
  rw [← LinearMap.compl₂_apply (cyclicShuffle f g p (q + 1) n)]
  refine eq_zero_of_word _ (fun a u b v hu hv ↦ ?_) x y
  rw [LinearMap.compl₂_apply]
  refine (map_B_word g (cyclicShuffle f g p (q + 1) n (word k A p (a :: u)))
    (L := fun _ ↦ 0) (fun t ht ↦ ?_) b hv).trans (cyclicSum_zero _ _)
  rw [cyclicShuffle_word f g n hu ht, cyclicShuffleSum_word_eq_zero _ (by simp), zsmul_zero]

/-- The Hochschild boundary of the word with initial letter `1` and nonempty tail `w`: the first and
the last face remove the initial unit. -/
private theorem b_word_one (n : ℕ) {w : List C} (hw : w ≠ []) :
    b k C n (word k C (n + 1) (1 :: w)) =
      word k C n w - barSum w (fun t ↦ word k C n (1 :: t)) +
        (-1 : ℤ) ^ w.length • elimLast (fun d t ↦ word k C n (d :: t)) w := by
  obtain ⟨c, w, rfl⟩ := exists_cons_of_ne_nil hw
  simp [b_word, hochschildSum_def]

/-- The boundary of the cyclic shuffle product of two words, in terms of sums over words. -/
private theorem b_cyclicShuffle_word (hfg : ∀ a b, Commute (f a) (g b)) {p q : ℕ} (n : ℕ)
    {u : List A} {v : List A'} (hu : u.length = p) (hv : v.length = q) (a : A) (b' : A') :
    b k C (n + 1) (cyclicShuffle f g p q (n + 1) (word k A p (a :: u)) (word k A' q (b' :: v))) =
      cyclicSum (f a) (u.map f) (fun t ↦ shuffleSum t (v.map g) fun w ↦ word k C (n + 1)
        (g b' :: w)) +
      (-1 : ℤ) ^ p • cyclicSum (g b') (v.map g) (fun t ↦ shuffleSum (u.map f) t fun w ↦
        word k C (n + 1) (f a :: w)) -
      (-1 : ℤ) ^ p • hochschildSum (f a) (u.map f) (fun c t ↦
        cyclicShuffleSum c t (g b') (v.map g) fun w ↦ word k C (n + 1) (1 :: w)) +
      hochschildSum (g b') (v.map g) (fun c t ↦
        cyclicShuffleSum (f a) (u.map f) c t fun w ↦ word k C (n + 1) (1 :: w)) -
      shuffleSum (u.map f) (v.map g) (fun w ↦
        cyclicSum (f a * g b') w fun t ↦ word k C (n + 1) (1 :: t)) := by
  have h₁ := cyclicShuffleSum_add_elimLast (f a) (u.map f) (g b') (v.map g) (word k C (n + 1))
  have h₂ := cyclicShuffleSum_barSum (commute_of_mem f g hfg u (b' :: v))
    (commute_of_mem f g hfg [a] v (f a) (by simp)) fun t ↦ word k C (n + 1) (1 :: t)
  rw [length_map, length_map, hu, hv] at h₁
  rw [length_map, hu] at h₂
  rw [cyclicShuffle_word f g _ hu hv, map_zsmul, map_cyclicShuffleSum,
    cyclicShuffleSum_congr (G := fun w ↦ word k C (n + 1) w -
      barSum w (fun t ↦ word k C (n + 1) (1 :: t)) +
        (-1 : ℤ) ^ (p + q) • elimLast (fun d t ↦ word k C (n + 1) (d :: t)) w) fun w hw ↦ ?_,
    cyclicShuffleSum_add, cyclicShuffleSum_sub, cyclicShuffleSum_zsmul, h₂, sub_add_eq_add_sub, h₁]
  · rcases neg_one_pow_eq_or ℤ p with h | h <;> rw [h] <;> module
  · have hl : w.length = p + q + 2 := by rw [hw.length_eq]; simp [hu, hv]; omega
    rw [b_word_one _ (by rintro rfl; simp at hl), hl, pow_add _ (p + q) 2]
    simp

/-- **The cyclic shuffle product corrects the failure of Connes' boundary to be a derivation** of
the shuffle product, if the images of `f` and `g` commute. -/
theorem b_cyclicShuffle (hfg : ∀ a b, Commute (f a) (g b)) {p q : ℕ} (n : ℕ)
    (x : normalizedHochschildChains k A p) (y : normalizedHochschildChains k A' q) :
    b k C (n + 1) (cyclicShuffle f g p q (n + 1) x y) =
      cyclicShuffle f g (p - 1) q n (bPred k A p x) y +
        (-1 : ℤ) ^ p • cyclicShuffle f g p (q - 1) n x (bPred k A' q y) +
      shuffle f g (p + 1) q (n + 1) (B k A p x) y +
        (-1 : ℤ) ^ p • shuffle f g p (q + 1) (n + 1) x (B k A' q y) -
      B k C n (shuffle f g p q n x y) := by
  have h := eq_add_zsmul_of_word ((cyclicShuffle f g p q (n + 1)).compr₂ (b k C (n + 1)))
    ((cyclicShuffle f g (p - 1) q n).comp (bPred k A p) +
      (shuffle f g (p + 1) q (n + 1)).comp (B k A p) - (shuffle f g p q n).compr₂ (B k C n))
    ((cyclicShuffle f g p (q - 1) n).compl₂ (bPred k A' q) +
      (shuffle f g p (q + 1) (n + 1)).compl₂ (B k A' q))
    ((-1) ^ p) (fun a u b' v hu hv ↦ ?_) x y
  · rw [LinearMap.compr₂_apply] at h
    rw [h]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply, LinearMap.compr₂_apply, zsmul_add]
    abel
  have h₁ : cyclicShuffle f g (p - 1) q n (bPred k A p (word k A p (a :: u)))
      (word k A' q (b' :: v)) = -(-1 : ℤ) ^ p • hochschildSum (f a) (u.map f) (fun c t ↦
        cyclicShuffleSum c t (g b') (v.map g) fun w ↦ word k C (n + 1) (1 :: w)) := by
    cases p with
    | zero => simp [length_eq_zero_iff.1 hu]
    | succ p =>
      rw [← hochschildSum_zsmul, pow_succ, mul_neg_one, neg_neg,
        ← LinearMap.flip_apply (cyclicShuffle f g (p + 1 - 1) q n)]
      exact map_bPred_word f ((cyclicShuffle f g p q n).flip (word k A' q (b' :: v)))
        (L := fun c t ↦ (-1 : ℤ) ^ p • cyclicShuffleSum c t (g b') (v.map g) fun w ↦
          word k C (n + 1) (1 :: w))
        (fun d t ht ↦ by rw [LinearMap.flip_apply]; exact cyclicShuffle_word f g n ht hv d b') a hu
  have h₂ : cyclicShuffle f g p (q - 1) n (word k A p (a :: u))
      (bPred k A' q (word k A' q (b' :: v))) = (-1 : ℤ) ^ p • hochschildSum (g b') (v.map g)
        (fun c t ↦ cyclicShuffleSum (f a) (u.map f) c t fun w ↦ word k C (n + 1) (1 :: w)) := by
    rw [← hochschildSum_zsmul]
    exact map_bPred_word g _ (fun d t ht ↦ cyclicShuffle_word f g n hu ht a d) b' hv
  have h₃ : shuffle f g (p + 1) q (n + 1) (B k A p (word k A p (a :: u)))
      (word k A' q (b' :: v)) = cyclicSum (f a) (u.map f) (fun t ↦ shuffleSum t (v.map g) fun w ↦
        word k C (n + 1) (g b' :: w)) := by
    rw [← LinearMap.flip_apply (shuffle f g (p + 1) q (n + 1))]
    exact map_B_word f ((shuffle f g (p + 1) q (n + 1)).flip (word k A' q (b' :: v)))
      (fun t ht ↦ by rw [LinearMap.flip_apply, shuffle_word f g _ ht hv, map_one, one_mul]) a hu
  have h₄ : shuffle f g p (q + 1) (n + 1) (word k A p (a :: u))
      (B k A' q (word k A' q (b' :: v))) = cyclicSum (g b') (v.map g) (fun t ↦
        shuffleSum (u.map f) t fun w ↦ word k C (n + 1) (f a :: w)) :=
    map_B_word g _ (fun t ht ↦ by rw [shuffle_word f g _ hu ht, map_one, mul_one]) b' hv
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LinearMap.compr₂_apply]
  rw [b_cyclicShuffle_word f g hfg n hu hv, h₁, h₂, h₃, h₄, shuffle_word f g _ hu hv,
    map_shuffleSum]
  simp only [B_word]
  rcases neg_one_pow_eq_or ℤ p with h | h <;> rw [h] <;> module

/-- **On cycles, Connes' boundary is a signed derivation for the shuffle product** up to a boundary,
namely the boundary of the cyclic shuffle product. -/
theorem B_shuffle_of_bPred_eq_zero (hfg : ∀ a b, Commute (f a) (g b)) {p q : ℕ} (n : ℕ)
    {x : normalizedHochschildChains k A p} {y : normalizedHochschildChains k A' q}
    (hx : bPred k A p x = 0) (hy : bPred k A' q y = 0) :
    B k C n (shuffle f g p q n x y) = shuffle f g (p + 1) q (n + 1) (B k A p x) y +
      (-1 : ℤ) ^ p • shuffle f g p (q + 1) (n + 1) x (B k A' q y) -
        b k C (n + 1) (cyclicShuffle f g p q (n + 1) x y) := by
  rw [b_cyclicShuffle f g hfg, hx, hy, map_zero, map_zero, LinearMap.zero_apply, zsmul_zero]
  abel

/-! ### Functoriality -/

section Functoriality

variable {D A₀ A₀' : Type*} [Ring D] [Algebra k D] [Ring A₀] [Algebra k A₀] [Ring A₀']
  [Algebra k A₀']

/-- Two bilinear maps on normalized chains agree if they agree on pairs of words of the appropriate
lengths. -/
private theorem eq_of_word {M : Type*} [AddCommGroup M] [Module k M] {p q : ℕ}
    (φ ψ : normalizedHochschildChains k A p →ₗ[k] normalizedHochschildChains k A' q →ₗ[k] M)
    (h : ∀ (a : A) (u : List A) (b : A') (v : List A'), u.length = p → v.length = q →
      φ (word k A p (a :: u)) (word k A' q (b :: v)) =
        ψ (word k A p (a :: u)) (word k A' q (b :: v)))
    (x : normalizedHochschildChains k A p) (y : normalizedHochschildChains k A' q) :
    φ x y = ψ x y := by
  simpa using eq_add_zsmul_of_word φ ψ 0 0 (fun a u b v hu hv ↦ by simpa using h a u b v hu hv) x y

/-- The shuffle product is natural in the algebra of its values. -/
theorem map_shuffle (h : C →ₐ[k] D) (p q n : ℕ) (x : normalizedHochschildChains k A p)
    (y : normalizedHochschildChains k A' q) :
    map h n (shuffle f g p q n x y) = shuffle (h.comp f) (h.comp g) p q n x y := by
  rw [← LinearMap.compr₂_apply (shuffle f g p q n)]
  refine eq_of_word _ _ (fun a u b v hu hv ↦ ?_) x y
  rw [LinearMap.compr₂_apply, shuffle_word f g n hu hv, shuffle_word _ _ n hu hv, map_shuffleSum,
    AlgHom.coe_comp, AlgHom.coe_comp, ← List.map_map, ← List.map_map, shuffleSum_map]
  simp

/-- The shuffle product is natural in the algebras of its two factors. -/
theorem shuffle_map_map (f' : A₀ →ₐ[k] A) (g' : A₀' →ₐ[k] A') (p q n : ℕ)
    (x : normalizedHochschildChains k A₀ p) (y : normalizedHochschildChains k A₀' q) :
    shuffle f g p q n (map f' p x) (map g' q y) =
      shuffle (f.comp f') (g.comp g') p q n x y := by
  rw [← LinearMap.compl₁₂_apply (shuffle f g p q n)]
  refine eq_of_word _ _ (fun a u b v hu hv ↦ ?_) x y
  rw [LinearMap.compl₁₂_apply, map_word, map_word, map_cons, map_cons,
    shuffle_word f g n (by rwa [length_map]) (by rwa [length_map]), shuffle_word _ _ n hu hv]
  simp

/-- The cyclic shuffle product is natural in the algebra of its values. -/
theorem map_cyclicShuffle (h : C →ₐ[k] D) (p q n : ℕ) (x : normalizedHochschildChains k A p)
    (y : normalizedHochschildChains k A' q) : map h (n + 1) (cyclicShuffle f g p q n x y) =
      cyclicShuffle (h.comp f) (h.comp g) p q n x y := by
  rw [← LinearMap.compr₂_apply (cyclicShuffle f g p q n)]
  refine eq_of_word _ _ (fun a u b v hu hv ↦ ?_) x y
  rw [LinearMap.compr₂_apply, cyclicShuffle_word f g n hu hv, cyclicShuffle_word _ _ n hu hv,
    map_zsmul, map_cyclicShuffleSum, AlgHom.coe_comp, AlgHom.coe_comp, ← List.map_map,
    ← List.map_map, Function.comp_apply, Function.comp_apply, cyclicShuffleSum_map]
  simp

/-- The cyclic shuffle product is natural in the algebras of its two factors. -/
theorem cyclicShuffle_map_map (f' : A₀ →ₐ[k] A) (g' : A₀' →ₐ[k] A') (p q n : ℕ)
    (x : normalizedHochschildChains k A₀ p) (y : normalizedHochschildChains k A₀' q) :
    cyclicShuffle f g p q n (map f' p x) (map g' q y) =
      cyclicShuffle (f.comp f') (g.comp g') p q n x y := by
  rw [← LinearMap.compl₁₂_apply (cyclicShuffle f g p q n)]
  refine eq_of_word _ _ (fun a u b v hu hv ↦ ?_) x y
  rw [LinearMap.compl₁₂_apply, map_word, map_word, map_cons, map_cons,
    cyclicShuffle_word f g n (by rwa [length_map]) (by rwa [length_map]),
    cyclicShuffle_word _ _ n hu hv]
  simp

end Functoriality

end Product

end normalizedHochschildChains

end TauCeti
