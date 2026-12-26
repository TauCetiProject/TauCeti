/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Fin
public import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Data.Sym.Basic

/-!
# Colour sequences of fixed content

`TauCeti.KLR.Seq ν` is the set of colour sequences of content `ν : I →₀ ℕ`. Its length is
`ν.degree`, the sum of the multiplicities. These sequences index the idempotents in the
presentation of a quiver Hecke algebra and the summands of its polynomial representation.

The colour type may be infinite: every sequence takes values in the finite support of `ν`.
We construct the finite, nonempty indexing type, the left action of permutations of strand
positions, exchanges of two strands, and equivalences for injective relabellings and restriction
to a subtype containing the support. The action uses the inverse permutation, so that
`(w • i)(r) = i(w⁻¹(r))`.

The conventions follow Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
-/

public section

namespace TauCeti.KLR

variable {I J : Type*}

/-- Colour sequences with multiplicities `ν`. No finiteness assumption on the colours is needed. -/
-- The module compiler needs the body to compile the coercion and constructor definitions.
@[expose]
def Seq (ν : I →₀ ℕ) : Type _ :=
  {i : Fin ν.degree → I // (List.ofFn i : Multiset I) = ν.toMultiset}

namespace Seq

variable {ν : I →₀ ℕ}

instance : CoeFun (Seq ν) (fun _ => Fin ν.degree → I) := ⟨Subtype.val⟩

@[ext]
theorem ext {i j : Seq ν} (h : ∀ r, i r = j r) : i = j :=
  Subtype.ext (funext h)

/-- A fixed-content sequence is determined by its underlying colour function. -/
theorem coe_injective : Function.Injective (fun i : Seq ν => (i : Fin ν.degree → I)) :=
  fun _ _ h => ext (congrFun h)

/-- Equality of underlying colour functions is equality of fixed-content sequences. -/
@[simp]
theorem coe_inj {i j : Seq ν} :
    (i : Fin ν.degree → I) = (j : Fin ν.degree → I) ↔ i = j :=
  coe_injective.eq_iff

/-- The multiset of colours of a sequence is its prescribed content. -/
@[simp]
theorem ofFn_eq (i : Seq ν) : (List.ofFn i : Multiset I) = ν.toMultiset :=
  i.property

/-- Construct a sequence from its ordered colours and their multiset content. -/
def mk (f : Fin ν.degree → I) (h : (List.ofFn f : Multiset I) = ν.toMultiset) : Seq ν :=
  ⟨f, h⟩

@[simp]
theorem mk_apply (f : Fin ν.degree → I) (h : (List.ofFn f : Multiset I) = ν.toMultiset)
    (r : Fin ν.degree) : mk f h r = f r := (rfl)

/-- Construct a sequence by checking the multiplicity of each colour, including colours
outside the support. -/
def ofCounts [DecidableEq I] (f : Fin ν.degree → I)
    (h : ∀ c, (Finset.univ.filter (fun r => f r = c)).card = ν c) : Seq ν :=
  ⟨f, Multiset.ext.mpr fun c => by simpa using h c⟩

@[simp]
theorem ofCounts_apply [DecidableEq I] (f : Fin ν.degree → I)
    (h : ∀ c, (Finset.univ.filter (fun r => f r = c)).card = ν c) (r : Fin ν.degree) :
    ofCounts f h r = f r := (rfl)

/-- The number of strands of a given colour. -/
@[simp]
theorem card_filter_apply_eq [DecidableEq I] (i : Seq ν) (c : I) :
    (Finset.univ.filter (fun r => i r = c)).card = ν c := by
  simpa only [Multiset.coe_count, List.count_ofFn, Finsupp.count_toMultiset] using
    congrArg (Multiset.count c) i.ofFn_eq

/-- A colour occurs in the sequence exactly when it is in the support of its content. -/
theorem exists_apply_eq_iff (i : Seq ν) (c : I) :
    (∃ r, i r = c) ↔ c ∈ ν.support := by
  simpa only [Multiset.mem_coe, List.mem_ofFn, Finsupp.mem_toMultiset] using
    (congrArg (fun s : Multiset I => c ∈ s) i.ofFn_eq).to_iff

/-- Every strand has a colour in the finite support of the content. -/
theorem apply_mem_support (i : Seq ν) (r : Fin ν.degree) : i r ∈ ν.support :=
  (i.exists_apply_eq_iff _).mp ⟨r, rfl⟩

/-- A product of functions of strand colours depends only on the content. -/
@[to_additive /-- A sum of functions of strand colours depends only on the content. -/]
theorem prod_comp {M : Type*} [CommMonoid M]
    (i : Seq ν) (f : I → M) :
    ∏ r, f (i r) = ν.prod (fun c m => f c ^ m) := by
  classical
  rw [Finsupp.prod, ← prod_pow_card_filter_eq_prod_comp (s := Finset.univ) (t := ν.support)
    (g := fun r => i r) (fun r _ => i.apply_mem_support r) f]
  exact Finset.prod_congr rfl fun j _ => congrArg (f j ^ ·) (i.card_filter_apply_eq j)

instance [DecidableEq I] : DecidableEq (Seq ν) := inferInstanceAs (DecidableEq (Subtype _))

/-- A sequence of content `ν`, read as a sequence with values in the support of `ν`. -/
def toSupport (i : Seq ν) : Fin ν.degree → ν.support :=
  fun r => ⟨i r, i.apply_mem_support r⟩

@[simp]
theorem coe_toSupport_apply (i : Seq ν) (r : Fin ν.degree) : (i.toSupport r : I) = i r := (rfl)

/-- A sequence is determined by its support-valued sequence. -/
theorem toSupport_injective : Function.Injective (toSupport (ν := ν)) :=
  fun _ _ h => ext fun r => by rw [← coe_toSupport_apply, h, coe_toSupport_apply]

instance : Finite (Seq ν) := Finite.of_injective _ toSupport_injective

noncomputable instance : Fintype (Seq ν) := Fintype.ofFinite _

instance : Nonempty (Seq ν) := by
  obtain ⟨f, hf⟩ := Sym.ofFn_surjective ⟨ν.toMultiset, Finsupp.card_toMultiset ν⟩
  exact ⟨mk f ((Sym.coe_ofFn f).symm.trans
    (congrArg (fun s : Sym I ν.degree => (s : Multiset I)) hf))⟩

/-- Permute strand positions on the left, using the inverse permutation on the argument. -/
instance : MulAction (Equiv.Perm (Fin ν.degree)) (Seq ν) where
  smul w i := ⟨i ∘ w.symm,
    (Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm w⁻¹ i)).trans i.ofFn_eq⟩
  one_smul _ := ext fun _ => rfl
  mul_smul _ _ _ := ext fun _ => rfl

@[simp]
theorem smul_apply (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) (r : Fin ν.degree) :
    (w • i) r = i (w.symm r) := (rfl)

/-- Reading a permuted sequence in the support permutes the support-valued sequence. -/
theorem toSupport_smul (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) :
    (w • i).toSupport = i.toSupport ∘ ⇑w⁻¹ :=
  funext fun r => Subtype.ext (by simp [Equiv.Perm.inv_def])

/-- A permutation fixes a sequence exactly when it preserves the colour of every strand. -/
theorem smul_eq_self_iff (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) :
    w • i = i ↔ ∀ r, i (w r) = i r := by
  constructor
  · intro h r
    have := congrArg (fun j : Seq ν => j (w r)) h
    simpa using this.symm
  · intro h
    apply ext
    intro r
    simpa using (h (w.symm r)).symm

/-- Any two sequences of the same content are related by a permutation of their positions. -/
instance : MulAction.IsPretransitive (Equiv.Perm (Fin ν.degree)) (Seq ν) where
  exists_smul_eq i j := by
    have h : Sym.ofFn i = Sym.ofFn j := Sym.coe_injective (by
      simpa only [Sym.coe_ofFn] using i.ofFn_eq.trans j.ofFn_eq.symm)
    obtain ⟨w, hw⟩ := Sym.ofFn_eq_ofFn_iff.mp h
    exact ⟨w⁻¹, ext fun r => by
      simpa only [smul_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Function.comp_apply] using
        congrFun hw r⟩

/-- Exchange the colours at two positions. Adjacent positions give the simple transpositions
used in the KLR presentation. -/
def swap (a b : Fin ν.degree) (i : Seq ν) : Seq ν :=
  Equiv.swap a b • i

/-- Strand exchange is the action of the corresponding transposition. -/
theorem swap_def (a b : Fin ν.degree) (i : Seq ν) :
    swap a b i = Equiv.swap a b • i := (rfl)

@[simp]
theorem swap_apply (a b : Fin ν.degree) (i : Seq ν) (r : Fin ν.degree) :
    swap a b i r = i (Equiv.swap a b r) := by
  simp [swap]

@[simp]
theorem swap_swap (a b : Fin ν.degree) (i : Seq ν) :
    swap a b (swap a b i) = i := by ext; simp

/-- Exchanging strands fixes the sequence precisely when their colours agree. -/
@[simp]
theorem swap_eq_self_iff (a b : Fin ν.degree) (i : Seq ν) :
    swap a b i = i ↔ i a = i b := by
  constructor
  · intro h
    simpa using (congrArg (fun j : Seq ν => j a) h).symm
  · intro h
    exact ext fun r => by simpa only [swap_apply] using Equiv.apply_swap_eq_self h r

/-- Relabel every colour, adding multiplicities when the relabelling identifies colours. -/
noncomputable def map (f : I → J) (i : Seq ν) : Seq (ν.mapDomain f) :=
  ⟨fun r => f (i (Fin.cast (Finsupp.degree_mapDomain f ν) r)), by
    have h := congrArg (fun l : List J => (l : Multiset J))
      (List.ofFn_congr (Finsupp.degree_mapDomain f ν).symm (f ∘ i))
    refine h.symm.trans ?_
    rw [← List.map_ofFn, ← Multiset.map_coe, i.ofFn_eq, Finsupp.toMultiset_map]⟩

@[simp]
theorem map_apply (f : I → J) (i : Seq ν) (r : Fin (ν.mapDomain f).degree) :
    map f i r = f (i (Fin.cast (Finsupp.degree_mapDomain f ν) r)) := (rfl)

/-- Relabelling commutes with permuting strand positions, after transporting their indices. -/
theorem map_smul (f : I → J) (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) :
    map f (w • i) =
      (finCongr (Finsupp.degree_mapDomain f ν).symm).permCongr w • map f i := by
  ext r
  simp [Equiv.permCongr_def]

/-- Relabelling commutes with exchanging strands. -/
theorem map_swap (f : I → J) (a b : Fin ν.degree) (i : Seq ν) :
    map f (swap a b i) = swap (Fin.cast (Finsupp.degree_mapDomain f ν).symm a)
      (Fin.cast (Finsupp.degree_mapDomain f ν).symm b) (map f i) := by
  simpa only [swap_def, Equiv.permCongr_def, Equiv.symm_trans_swap_trans, finCongr_apply] using
    map_smul f (Equiv.swap a b) i

/-- Relabelling preserves the order of the colours in the tuple. -/
theorem ofFn_map (f : I → J) (i : Seq ν) :
    List.ofFn (map f i) = (List.ofFn i).map f := by
  rw [List.map_ofFn]
  exact (List.ofFn_congr (Finsupp.degree_mapDomain f ν).symm (f ∘ i)).symm

/-- Injective relabellings distinguish sequences. -/
theorem map_injective {f : I → J} (hf : Function.Injective f) :
    Function.Injective (map (ν := ν) f) := by
  intro i j h
  apply ext
  intro r
  apply hf
  have hr := congrArg (fun k : Seq (ν.mapDomain f) =>
    k (Fin.cast (Finsupp.degree_mapDomain f ν).symm r)) h
  simpa using hr

/-- Every sequence with relabelled content comes from a sequence of the original content,
even when the relabelling identifies colours. -/
theorem map_surjective (f : I → J) : Function.Surjective (map (ν := ν) f) := by
  intro j
  obtain ⟨i⟩ := (inferInstance : Nonempty (Seq ν))
  obtain ⟨w, hw⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin (ν.mapDomain f).degree))
    (map f i) j
  obtain ⟨v, rfl⟩ :=
    (finCongr (Finsupp.degree_mapDomain f ν).symm).permCongr.surjective w
  exact ⟨v • i, (map_smul f v i).trans hw⟩

/-- An injective change of colour names is an equivalence on sequences of fixed content. -/
noncomputable def mapEquiv (f : I ↪ J) : Seq ν ≃ Seq (ν.mapDomain f) :=
  Equiv.ofBijective (map f) ⟨map_injective f.injective, map_surjective f⟩

@[simp]
theorem mapEquiv_apply (f : I ↪ J) (i : Seq ν) : mapEquiv f i = map f i := (rfl)

/-- Recovering a sequence through an injective relabelling preserves each strand colour. -/
@[simp]
theorem apply_mapEquiv_symm_apply (f : I ↪ J) (j : Seq (ν.mapDomain f)) (r : Fin ν.degree) :
    f ((mapEquiv f).symm j r) = j (Fin.cast (Finsupp.degree_mapDomain f ν).symm r) := by
  have h := congrArg (fun k : Seq (ν.mapDomain f) =>
    k (Fin.cast (Finsupp.degree_mapDomain f ν).symm r)) ((mapEquiv f).apply_symm_apply j)
  simpa only [mapEquiv_apply, map_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using h

/-- Transport a sequence along an equality of contents, preserving each strand colour. -/
def congr {μ : I →₀ ℕ} (h : ν = μ) : Seq ν ≃ Seq μ where
  toFun i := mk (fun r => i (Fin.cast (congrArg Finsupp.degree h).symm r)) (by
    rw [← List.ofFn_congr (congrArg Finsupp.degree h), ofFn_eq, h])
  invFun j := mk (fun r => j (Fin.cast (congrArg Finsupp.degree h) r)) (by
    rw [← List.ofFn_congr (congrArg Finsupp.degree h).symm, ofFn_eq, h])
  left_inv i := by ext; simp
  right_inv j := by ext; simp

@[simp]
theorem congr_apply {μ : I →₀ ℕ} (h : ν = μ) (i : Seq ν) (r : Fin μ.degree) :
    congr h i r = i (Fin.cast (congrArg Finsupp.degree h).symm r) := (rfl)

@[simp]
theorem congr_symm_apply {μ : I →₀ ℕ} (h : ν = μ) (j : Seq μ) (r : Fin ν.degree) :
    (congr h).symm j r = j (Fin.cast (congrArg Finsupp.degree h) r) := (rfl)

/-- Transport along reflexivity leaves a sequence unchanged. -/
@[simp]
theorem congr_refl (i : Seq ν) : congr rfl i = i := by
  ext r
  simp

/-- Consecutive transports agree with transport along the composite equality. -/
theorem congr_trans {μ ρ : I →₀ ℕ} (h : ν = μ) (k : μ = ρ) (i : Seq ν) :
    congr k (congr h i) = congr (h.trans k) i := by
  ext r
  simp

/-- Transporting content commutes with permuting strand positions. -/
theorem congr_smul {μ : I →₀ ℕ} (h : ν = μ)
    (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) :
    congr h (w • i) =
      (finCongr (congrArg Finsupp.degree h)).permCongr w • congr h i := by
  ext r
  simp [Equiv.permCongr_def]

/-- Transporting content commutes with exchanging strands. -/
theorem congr_swap {μ : I →₀ ℕ} (h : ν = μ) (a b : Fin ν.degree) (i : Seq ν) :
    congr h (swap a b i) = swap (Fin.cast (congrArg Finsupp.degree h) a)
      (Fin.cast (congrArg Finsupp.degree h) b) (congr h i) := by
  simpa only [swap_def, Equiv.permCongr_def, Equiv.symm_trans_swap_trans, finCongr_apply] using
    congr_smul h (Equiv.swap a b) i

/-- Restrict the colour set to any subtype containing the support of the content. In particular,
taking `p = (· ∈ ν.support)` reduces the indexing type to finitely many colours. -/
noncomputable def restrictEquiv (p : I → Prop) (hp : ∀ c ∈ ν.support, p c) :
    Seq ν ≃ Seq (ν.subtypeDomain p) :=
  ((mapEquiv (Function.Embedding.subtype p)).trans
    (congr (ν := (ν.subtypeDomain p).mapDomain (Function.Embedding.subtype p))
      (by simpa only [Function.Embedding.coe_subtype] using
        ν.mapDomain_subtypeDomain_of_support_subset p hp))).symm

/-- The inverse restriction equivalence forgets the subtype on each strand. -/
@[simp]
theorem restrictEquiv_symm_apply (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (j : Seq (ν.subtypeDomain p)) (r : Fin ν.degree) :
    (restrictEquiv p hp).symm j r =
      (j (Fin.cast (ν.degree_subtypeDomain_of_support_subset p hp).symm r) : I) := by
  simp only [restrictEquiv, Equiv.symm_symm, Equiv.trans_apply, congr_apply, mapEquiv_apply,
    map_apply, Fin.cast_cast, Function.Embedding.subtype_apply]

/-- The inverse restriction equivalence simply forgets the subtype on each strand colour. -/
@[simp]
theorem ofFn_restrictEquiv_symm (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (j : Seq (ν.subtypeDomain p)) :
    List.ofFn ((restrictEquiv p hp).symm j) = (List.ofFn j).map Subtype.val := by
  rw [List.map_ofFn, List.ofFn_congr (ν.degree_subtypeDomain_of_support_subset p hp)]
  apply congrArg List.ofFn
  funext r
  simp only [restrictEquiv_symm_apply, Function.comp_apply]

/-- Forgetting the restricted colour type recovers exactly the original ordered sequence. -/
theorem map_val_ofFn_restrictEquiv (p : I → Prop) (hp : ∀ c ∈ ν.support, p c) (i : Seq ν) :
    (List.ofFn (restrictEquiv p hp i)).map Subtype.val = List.ofFn i := by
  rw [← ofFn_restrictEquiv_symm p hp, Equiv.symm_apply_apply]

/-- Restriction preserves the colour of every strand. -/
@[simp]
theorem restrictEquiv_apply (p : I → Prop) (hp : ∀ c ∈ ν.support, p c) (i : Seq ν)
    (r : Fin (ν.subtypeDomain p).degree) :
    (restrictEquiv p hp i r : I) =
      i (Fin.cast (ν.degree_subtypeDomain_of_support_subset p hp) r) := by
  have h := congrArg (fun k : Seq ν =>
    k (Fin.cast (ν.degree_subtypeDomain_of_support_subset p hp) r))
    ((restrictEquiv p hp).symm_apply_apply i)
  simpa only [restrictEquiv_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using h

/-- Restricting colours commutes with the action on strand positions. -/
theorem restrictEquiv_smul (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) :
    restrictEquiv p hp (w • i) =
      (finCongr (ν.degree_subtypeDomain_of_support_subset p hp).symm).permCongr w •
        restrictEquiv p hp i := by
  ext r
  simp [Equiv.permCongr_def]

/-- Restricting colours commutes with exchanging strands. -/
theorem restrictEquiv_swap (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (a b : Fin ν.degree) (i : Seq ν) :
    restrictEquiv p hp (swap a b i) =
      swap (Fin.cast (ν.degree_subtypeDomain_of_support_subset p hp).symm a)
        (Fin.cast (ν.degree_subtypeDomain_of_support_subset p hp).symm b)
        (restrictEquiv p hp i) := by
  simpa only [swap_def, Equiv.permCongr_def, Equiv.symm_trans_swap_trans, finCongr_apply] using
    restrictEquiv_smul p hp (Equiv.swap a b) i

/-- The empty content has exactly one sequence. -/
noncomputable instance : Unique (Seq (0 : I →₀ ℕ)) where
  default := ⟨fun r => Fin.elim0 (Fin.cast (map_zero Finsupp.degree) r), by
    simp only [map_zero, List.ofFn_zero, Multiset.coe_nil]⟩
  uniq i := ext fun r => Fin.elim0 (Fin.cast (map_zero Finsupp.degree) r)

/-- The sequence with one colour repeated a prescribed number of times. -/
def replicate (c : I) (n : ℕ) : Seq (Finsupp.single c n) :=
  ⟨fun _ => c, by simp only [List.ofFn_const, Finsupp.degree_single,
    Finsupp.toMultiset_single, Multiset.nsmul_singleton, Multiset.coe_replicate]⟩

@[simp]
theorem replicate_apply (c : I) (n : ℕ) (r : Fin (Finsupp.single c n).degree) :
    replicate c n r = c := (rfl)

/-- With only one colour, the content determines every strand. -/
instance (c : I) (n : ℕ) : Subsingleton (Seq (Finsupp.single c n)) := by
  refine ⟨fun i j => ext fun r => ?_⟩
  have hi := i.apply_mem_support r
  have hj := j.apply_mem_support r
  have hi' := Finsupp.support_single_subset hi
  have hj' := Finsupp.support_single_subset hj
  exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hj').symm

end Seq

end TauCeti.KLR
