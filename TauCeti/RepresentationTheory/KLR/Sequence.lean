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
theorem count_color [DecidableEq I] (i : Seq ν) (c : I) :
    (Finset.univ.filter (fun r => i r = c)).card = ν c := by
  simpa only [Multiset.coe_count, List.count_ofFn, Finsupp.count_toMultiset] using
    congrArg (Multiset.count c) i.ofFn_eq

/-- A colour occurs in the sequence exactly when it is in the support of its content. -/
theorem exists_color_iff (i : Seq ν) (c : I) :
    (∃ r, i r = c) ↔ c ∈ ν.support := by
  simpa only [Multiset.mem_coe, List.mem_ofFn, Finsupp.mem_toMultiset] using
    (congrArg (fun s : Multiset I => c ∈ s) i.ofFn_eq).to_iff

/-- Every strand has a colour in the finite support of the content. -/
theorem color_mem_support (i : Seq ν) (r : Fin ν.degree) : i r ∈ ν.support :=
  (i.exists_color_iff _).mp ⟨r, rfl⟩

instance [DecidableEq I] : DecidableEq (Seq ν) := inferInstanceAs (DecidableEq (Subtype _))

instance : Finite (Seq ν) := by
  let f (i : Seq ν) : Fin ν.degree → ν.support := fun r => ⟨i r, i.color_mem_support r⟩
  exact Finite.of_injective f fun i j h => ext fun r => congrArg Subtype.val (congrFun h r)

noncomputable instance : Fintype (Seq ν) := Fintype.ofFinite _

instance : Nonempty (Seq ν) := by
  classical
  let l := ν.toMultiset.toList
  have hl : (l : Multiset I) = ν.toMultiset := Multiset.coe_toList _
  have hlen : l.length = ν.degree :=
    (Multiset.length_toList _).trans (Finsupp.card_toMultiset ν)
  refine ⟨⟨fun r => l.get (Fin.cast hlen.symm r), ?_⟩⟩
  rw [← List.ofFn_congr hlen l.get, List.ofFn_get]
  exact hl

/-- Permute strand positions on the left, using the inverse permutation on the argument. -/
instance : MulAction (Equiv.Perm (Fin ν.degree)) (Seq ν) where
  smul w i := ⟨i ∘ w.symm,
    (Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm w⁻¹ i)).trans i.ofFn_eq⟩
  one_smul _ := ext fun _ => rfl
  mul_smul _ _ _ := ext fun _ => rfl

@[simp]
theorem smul_apply (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) (r : Fin ν.degree) :
    (w • i) r = i (w.symm r) := (rfl)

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
    classical
    have hc (c : I) : Fintype.card {r // i r = c} = Fintype.card {r // j r = c} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, count_color i, count_color j]
    let e (c : I) : {r // i r = c} ≃ {r // j r = c} := Fintype.equivOfCardEq (hc c)
    refine ⟨Equiv.ofFiberEquiv e, ext fun r => ?_⟩
    exact (Equiv.ofFiberEquiv_map e ((Equiv.ofFiberEquiv e).symm r)).symm.trans
      (congrArg j ((Equiv.ofFiberEquiv e).apply_symm_apply r))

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
    ext r
    by_cases ha : r = a
    · subst r; simpa using h.symm
    by_cases hb : r = b
    · subst r; simpa using h
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]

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
  ext r
  simp only [map_apply, swap_apply]
  apply congrArg f
  apply congrArg i
  simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
    (Function.Injective.map_swap (Fin.cast_injective (Finsupp.degree_mapDomain f ν))
      (Fin.cast (Finsupp.degree_mapDomain f ν).symm a)
      (Fin.cast (Finsupp.degree_mapDomain f ν).symm b) r).symm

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
provided colours have not been identified. -/
theorem map_surjective {f : I → J} (hf : Function.Injective f) :
    Function.Surjective (map (ν := ν) f) := by
  classical
  intro j
  let h := Finsupp.degree_mapDomain f ν
  have hr (r : Fin ν.degree) : ∃ c, f c = j (Fin.cast h.symm r) :=
    Finsupp.mem_range_of_mapDomain_ne_zero
      (Finsupp.mem_support_iff.mp (j.color_mem_support _))
  choose g hg using hr
  have hm : (List.ofFn g : Multiset I) = ν.toMultiset := by
    apply Multiset.map_injective hf
    rw [Finsupp.toMultiset_map, Multiset.map_coe, List.map_ofFn]
    have he : f ∘ g = j ∘ Fin.cast h.symm := funext hg
    rw [he]
    exact (congrArg (fun l : List J => (l : Multiset J))
      (List.ofFn_congr h j)).symm.trans j.ofFn_eq
  refine ⟨⟨g, hm⟩, ext fun r => ?_⟩
  exact (map_apply f ⟨g, hm⟩ r).trans
    ((hg (Fin.cast h r)).trans (congrArg j (by simp)))

/-- An injective change of colour names is an equivalence on sequences of fixed content. -/
noncomputable def mapEquiv (f : I ↪ J) : Seq ν ≃ Seq (ν.mapDomain f) :=
  Equiv.ofBijective (map f) ⟨map_injective f.injective, map_surjective f.injective⟩

@[simp]
theorem mapEquiv_apply (f : I ↪ J) (i : Seq ν) : mapEquiv f i = map f i := (rfl)

/-- Recovering a sequence through an injective relabelling preserves each strand colour. -/
@[simp]
theorem apply_mapEquiv_symm_apply (f : I ↪ J) (j : Seq (ν.mapDomain f)) (r : Fin ν.degree) :
    f ((mapEquiv f).symm j r) = j (Fin.cast (Finsupp.degree_mapDomain f ν).symm r) := by
  have h := congrArg (fun k : Seq (ν.mapDomain f) =>
    k (Fin.cast (Finsupp.degree_mapDomain f ν).symm r)) ((mapEquiv f).apply_symm_apply j)
  simpa only [mapEquiv_apply, map_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using h

/-- Transporting along an equality of contents leaves the ordered list of colours unchanged. -/
theorem ofFn_cast {μ : I →₀ ℕ} (h : ν = μ) (i : Seq ν) :
    List.ofFn (Equiv.cast (congrArg Seq h) i) = List.ofFn i := by
  subst μ
  rfl

/-- Restrict the colour set to any subtype containing the support of the content. In particular,
taking `p = (· ∈ ν.support)` reduces the indexing type to finitely many colours. -/
noncomputable def restrictEquiv (p : I → Prop) (hp : ∀ c ∈ ν.support, p c) :
    Seq ν ≃ Seq (ν.subtypeDomain p) := by
  classical
  have h : (ν.subtypeDomain p).mapDomain Subtype.val = ν := by
    simpa only [← Set.eq_mem_ofPred p] using
      (Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp
  exact ((mapEquiv (Function.Embedding.subtype p)).trans
    (Equiv.cast (congrArg Seq h))).symm

/-- The inverse restriction equivalence simply forgets the subtype on each strand colour. -/
@[simp]
theorem ofFn_restrictEquiv_symm (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (j : Seq (ν.subtypeDomain p)) :
    List.ofFn ((restrictEquiv p hp).symm j) = (List.ofFn j).map Subtype.val := by
  have h : (ν.subtypeDomain p).mapDomain Subtype.val = ν := by
    simpa only [← Set.eq_mem_ofPred p] using
      (Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp
  exact (ofFn_cast h (mapEquiv (Function.Embedding.subtype p) j)).trans
    ((congrArg (fun k : Seq ((ν.subtypeDomain p).mapDomain (Function.Embedding.subtype p)) =>
      List.ofFn k) (mapEquiv_apply (Function.Embedding.subtype p) j)).trans
        (by simpa only [Function.Embedding.coe_subtype] using
          ofFn_map (Function.Embedding.subtype p) j))

/-- Forgetting the restricted colour type recovers exactly the original ordered sequence. -/
theorem ofFn_restrictEquiv (p : I → Prop) (hp : ∀ c ∈ ν.support, p c) (i : Seq ν) :
    (List.ofFn (restrictEquiv p hp i)).map Subtype.val = List.ofFn i := by
  rw [← ofFn_restrictEquiv_symm p hp, Equiv.symm_apply_apply]

/-- The inverse restriction equivalence forgets the subtype on each strand. -/
@[simp]
theorem restrictEquiv_symm_apply (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (j : Seq (ν.subtypeDomain p)) (r : Fin ν.degree) :
    (restrictEquiv p hp).symm j r = (j (Fin.cast (by
      simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using (congrArg Finsupp.degree
        ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)).symm) r) : I) := by
  have h := ofFn_restrictEquiv_symm p hp j
  rw [List.map_ofFn] at h
  have hd : ν.degree = (ν.subtypeDomain p).degree := by
    simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using (congrArg Finsupp.degree
      ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)).symm
  exact congrFun (List.ofFn_injective
    (h.trans (List.ofFn_congr hd.symm (Subtype.val ∘ j)))) r

/-- Restriction preserves the colour of every strand. -/
@[simp]
theorem restrictEquiv_apply (p : I → Prop) (hp : ∀ c ∈ ν.support, p c) (i : Seq ν)
    (r : Fin (ν.subtypeDomain p).degree) :
    (restrictEquiv p hp i r : I) = i (Fin.cast (by
      simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using congrArg Finsupp.degree
        ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)) r) := by
  have hd : (ν.subtypeDomain p).degree = ν.degree := by
    simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using congrArg Finsupp.degree
      ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)
  have h := congrArg (fun k : Seq ν => k (Fin.cast hd r))
    ((restrictEquiv p hp).symm_apply_apply i)
  simpa only [restrictEquiv_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using h

/-- Restricting colours commutes with the action on strand positions. -/
theorem restrictEquiv_smul (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (w : Equiv.Perm (Fin ν.degree)) (i : Seq ν) :
    restrictEquiv p hp (w • i) = Equiv.permCongr
      (finCongr (m := (ν.subtypeDomain p).degree) (by
        simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using
          (congrArg Finsupp.degree
            ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)).symm)) w •
        restrictEquiv p hp i := by
  ext r
  simp [Equiv.permCongr_def]

/-- Restricting colours commutes with exchanging strands. -/
theorem restrictEquiv_swap (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)
    (a b : Fin ν.degree) (i : Seq ν) :
    restrictEquiv p hp (swap a b i) = swap (Fin.cast (by
      simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using (congrArg Finsupp.degree
        ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)).symm) a)
      (Fin.cast (by
        simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using (congrArg Finsupp.degree
          ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)).symm) b)
        (restrictEquiv p hp i) := by
  have hd : (ν.subtypeDomain p).degree = ν.degree := by
    simpa only [Finsupp.degree_mapDomain, ← Set.eq_mem_ofPred p] using congrArg Finsupp.degree
      ((Finsupp.mapDomain_subtypeDomain_eq_self_iff (s := {c | p c})).mpr hp)
  ext r
  simp only [restrictEquiv_apply, swap_apply]
  apply congrArg i
  simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
    (Function.Injective.map_swap (Fin.cast_injective hd)
      (Fin.cast hd.symm a) (Fin.cast hd.symm b) r).symm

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
  have hi := i.color_mem_support r
  have hj := j.color_mem_support r
  have hi' := Finsupp.support_single_subset hi
  have hj' := Finsupp.support_single_subset hj
  exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hj').symm

end Seq

end TauCeti.KLR
