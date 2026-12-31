/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Vector.Basic
public import TauCeti.SetTheory.Descriptive.BorelColoring
public import TauCeti.SetTheory.Descriptive.HJGraph
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Encodable.Pi

/-!
# Approximations in Miller's proof of the local G₀ dichotomy

Miller's proof of the local G₀ dichotomy (and through it of the Glimm–Effros dichotomy) builds a
continuous map of Cantor space into a space `X` as the limit of finite approximations. The space
`X`, and the relations along which edges are built, are parametrized by Baire space: a map
`point : (ℕ → ℕ) → X`, and for each index `k` a map `edge k : (ℕ → ℕ) → X × X`. At index `k` the
edges join the words `w₀ ++ false :: t` and `w₁ ++ true :: t`, for a fixed pair `(w₀, w₁)` of words
of length `k` and every tail `t`. These choices are bundled as `TauCeti.LocalGZero.Data`.

In Miller's setting (`TauCeti.LocalGZero.Data.ofEvenOdd`), for an even/odd choice `(I, J)`
(`TauCeti.IsEvenOdd`), the pair at an even index `k` is the diagonal pair of the word of `I` of
length `k`, and `edge k` parametrizes the graph `G`; at an odd index `k` it is the pair of `J` of
length `k`, and `edge k` parametrizes the graph of the equivalence relation `E`.

* A *global `n`-approximation* (`TauCeti.LocalGZero.GlobalApproximation`) attaches a finite
  sequence of naturals of length `n` to each word of length `n`, and to each edge position of
  level `n` (`TauCeti.LocalGZero.EdgeIndex`): an index `k` with a tail `t`, `k + |t| + 1 = n`.
  There are countably many global approximations. An `m`-approximation *extends* an
  `n`-approximation when its sequences continue those of the latter along extended words; a
  *one-step extension* is an extending `(n + 1)`-approximation.
* A *local `n`-approximation* is a pair `(f, g)` of streams, `f s : ℕ → ℕ` at each word `s` of
  length `n` and `g e : ℕ → ℕ` at each edge position, such that `edge k (g e)` is the pair of
  points `point (f (w₀ ++ false :: t))` and `point (f (w₁ ++ true :: t))`. It is compatible with a
  global approximation whose sequences are the initial segments of its streams.
* `TauCeti.LocalGZero.Data.localApproximations p F Y` is the set of local approximations
  compatible with `p` whose points lie in one class of the equivalence relation `F` and in the
  set `Y`, and `p` is *terminal* for `(F, Y)` when no one-step extension of `p` has such a local
  approximation.

Two compatible local approximations whose points at the words `(w₀, w₁)` of index `n` are joined
by an edge, inside one `F`-class, glue into a local approximation compatible with a one-step
extension (`TauCeti.LocalGZero.Data.exists_extends_localApproximations_nonempty`). Hence at a
terminal approximation the points at `w₀` are independent for `F ∩ G` when the edges of index `n`
cover `G` and `w₀ = w₁` (Miller's Lemma 6), and the points at `w₀` and at `w₁` lie in different
classes of `E ≤ F` when the edges of index `n` cover `E` (Miller's Lemma 8).

## Main definitions

* `TauCeti.LocalGZero.Data`: the parametrizations and the words along which edges are built,
  and `TauCeti.LocalGZero.Data.ofEvenOdd`, Miller's data for an even/odd choice.
* `TauCeti.LocalGZero.EdgeIndex`: the edge positions of level `n`.
* `TauCeti.LocalGZero.GlobalApproximation`: global `n`-approximations, with
  `TauCeti.LocalGZero.GlobalApproximation.Extends` and the truncation of streams
  `TauCeti.LocalGZero.GlobalApproximation.truncate`.
* `TauCeti.LocalGZero.Data.IsLocalApproximation`: local `n`-approximations.
* `TauCeti.LocalGZero.Data.localApproximations`: the local approximations compatible with a
  global approximation, an equivalence relation and a set.
* `TauCeti.LocalGZero.Data.IsTerminal`, `TauCeti.LocalGZero.Data.terminalSet`: terminal global
  approximations.
* `TauCeti.LocalGZero.Data.fstPoints`, `TauCeti.LocalGZero.Data.sndPoints`: the points of the
  compatible local approximations at the two words of index `n`.

## Main results

* `TauCeti.LocalGZero.GlobalApproximation.instCountable`: there are countably many global
  `n`-approximations, and so countably many global approximations of all levels.
* `TauCeti.LocalGZero.Data.fstPoints_zero`: at level `0`, the points of the compatible local
  approximations are the parametrized points of `Y`.
* `TauCeti.LocalGZero.Data.exists_extends_localApproximations_nonempty`: the gluing of two
  local approximations along an edge.
* `TauCeti.LocalGZero.Data.IsTerminal.isIndependent_fstPoints`: Miller's Lemma 6.
* `TauCeti.LocalGZero.Data.IsTerminal.disjoint_image_quotientMk`: Miller's Lemma 8.

## References

* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), pp. 3–5.
-/

public section

open Set

namespace TauCeti.LocalGZero

/-- The data fixed in Miller's proof of the local G₀ dichotomy on a space `X`: a parametrization
`point` of points of `X` by Baire space; for each index `k`, a parametrization `edge k` of the
relation in which the edges of index `k` are to lie; and for each index `k`, the pair `word k` of
words of length `k` along which these edges are built. -/
structure Data (X : Type*) where
  /-- The parametrization of points. -/
  point : (ℕ → ℕ) → X
  /-- The parametrization of the relation containing the edges of each index. -/
  edge : ℕ → (ℕ → ℕ) → X × X
  /-- The pair of words of length `k` along which the edges of index `k` are built. -/
  word : (k : ℕ) → List.Vector Bool k × List.Vector Bool k

/-- An edge position of level `n`: an index `k` and a tail `t` with `k + |t| + 1 = n`. For data
with words `word k = (w₀, w₁)`, the edge at this position joins the words `w₀ ++ false :: t` and
`w₁ ++ true :: t` of length `n`. -/
@[ext]
structure EdgeIndex (n : ℕ) where
  /-- The index of the pair of words along which the edge is built. -/
  index : ℕ
  /-- The common tail of the two words of the edge. -/
  tail : List Bool
  /-- The two words of the edge have length `n`. -/
  index_add_length_add_one : index + tail.length + 1 = n

namespace EdgeIndex

/-- There are finitely many edge positions of each level. -/
instance (n : ℕ) : Finite (EdgeIndex n) := by
  have : Finite {t : List Bool | t.length < n} := (List.finite_length_lt Bool n).to_subtype
  refine Finite.of_injective (β := Fin n × {t : List Bool | t.length < n})
    (fun e => (⟨e.index, by have := e.index_add_length_add_one; omega⟩,
      ⟨e.tail, by have := e.index_add_length_add_one; simpa using (by omega : e.tail.length < n)⟩))
    ?_
  rintro ⟨k, t, h⟩ ⟨k', t', h'⟩ he
  simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rfl

/-- There is no edge position of level `0`. -/
instance : IsEmpty (EdgeIndex 0) :=
  ⟨fun e => by have := e.index_add_length_add_one; omega⟩

end EdgeIndex

namespace Data

variable {X : Type*} (S : Data X) {n : ℕ}

/-- The first word `w₀ ++ false :: t` of the edge at the position `e = (k, t)`, where
`(w₀, w₁) = S.word k`. -/
def edgeWordFst (e : EdgeIndex n) : List.Vector Bool n :=
  ⟨(S.word e.index).1.toList ++ false :: e.tail, by
    have := e.index_add_length_add_one
    simp only [List.length_append, List.Vector.toList_length, List.length_cons]
    omega⟩

/-- The second word `w₁ ++ true :: t` of the edge at the position `e = (k, t)`, where
`(w₀, w₁) = S.word k`. -/
def edgeWordSnd (e : EdgeIndex n) : List.Vector Bool n :=
  ⟨(S.word e.index).2.toList ++ true :: e.tail, by
    have := e.index_add_length_add_one
    simp only [List.length_append, List.Vector.toList_length, List.length_cons]
    omega⟩

@[simp]
theorem toList_edgeWordFst (e : EdgeIndex n) :
    (S.edgeWordFst e).toList = (S.word e.index).1.toList ++ false :: e.tail :=
  (rfl)

@[simp]
theorem toList_edgeWordSnd (e : EdgeIndex n) :
    (S.edgeWordSnd e).toList = (S.word e.index).2.toList ++ true :: e.tail :=
  (rfl)

/-! ### Miller's data for an even/odd choice -/

section EvenOdd

variable {I : Set (List Bool)} {J : Set (List Bool × List Bool)} (h : IsEvenOdd I J)
  (φX : (ℕ → ℕ) → X) (φG φE : (ℕ → ℕ) → X × X) {k : ℕ}

/-- Miller's data for an even/odd choice `(I, J)`, a parametrization `φX` of points, and
parametrizations `φG` of a graph and `φE` of the graph of an equivalence relation. At an even
index `k` the edges are built along the diagonal pair of the word of `I` of length `k`, as for
`G₀(even) = gSGraph I`, and parametrized by `φG`. At an odd index `k` they are built along the
pair of `J` of length `k`, as for `H₀(odd)`, and parametrized by `φE`. -/
noncomputable def ofEvenOdd : Data X where
  point := φX
  edge k := if Even k then φG else φE
  word k :=
    if hk : Even k then
      have hs : (h.existsUnique_I (k / 2)).exists.choose.length = k := by
        rw [(h.existsUnique_I (k / 2)).exists.choose_spec.2, Nat.two_mul_div_two_of_even hk]
      (⟨_, hs⟩, ⟨_, hs⟩)
    else
      have hs : (h.existsUnique_J (k / 2)).exists.choose.1.length = k := by
        rw [(h.existsUnique_J (k / 2)).exists.choose_spec.2,
          Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.1 hk)]
      (⟨_, hs⟩,
        ⟨_, (h.dense_J.length_eq (h.existsUnique_J (k / 2)).exists.choose_spec.1).symm.trans hs⟩)

@[simp]
theorem ofEvenOdd_point : (ofEvenOdd h φX φG φE).point = φX :=
  (rfl)

theorem ofEvenOdd_edge_of_even (hk : Even k) : (ofEvenOdd h φX φG φE).edge k = φG := by
  simp [ofEvenOdd, hk]

theorem ofEvenOdd_edge_of_odd (hk : Odd k) : (ofEvenOdd h φX φG φE).edge k = φE := by
  simp [ofEvenOdd, Nat.not_even_iff_odd.2 hk]

/-- At an even index `k`, the two words of the even/odd data agree. -/
theorem ofEvenOdd_word_snd_eq_fst_of_even (hk : Even k) :
    ((ofEvenOdd h φX φG φE).word k).2 = ((ofEvenOdd h φX φG φE).word k).1 := by
  simp only [ofEvenOdd, hk, ↓reduceDIte]
  rfl

/-- At an even index `k`, the first word of the even/odd data is the word of `I` of length `k`. -/
theorem ofEvenOdd_word_fst_mem_of_even (hk : Even k) :
    ((ofEvenOdd h φX φG φE).word k).1.toList ∈ I := by
  simp only [ofEvenOdd, hk, ↓reduceDIte, List.Vector.toList_mk]
  exact (h.existsUnique_I (k / 2)).exists.choose_spec.1

/-- At an odd index `k`, the two words of the even/odd data form the pair of `J` of length `k`. -/
theorem ofEvenOdd_word_mem_of_odd (hk : Odd k) :
    (((ofEvenOdd h φX φG φE).word k).1.toList, ((ofEvenOdd h φX φG φE).word k).2.toList) ∈ J := by
  simp only [ofEvenOdd, Nat.not_even_iff_odd.2 hk, ↓reduceDIte, List.Vector.toList_mk]
  exact (h.existsUnique_J (k / 2)).exists.choose_spec.1

/-- For a word `s` of `I`, the first word of the even/odd data at the index `s.length` is `s`. -/
theorem ofEvenOdd_word_fst_of_mem_I {s : List Bool} (hs : s ∈ I) :
    ((ofEvenOdd h φX φG φE).word s.length).1.toList = s := by
  have hk := h.even_I s hs
  refine (h.existsUnique_I (s.length / 2)).unique
    ⟨ofEvenOdd_word_fst_mem_of_even h φX φG φE hk, ?_⟩
    ⟨hs, (Nat.two_mul_div_two_of_even hk).symm⟩
  rw [List.Vector.toList_length, Nat.two_mul_div_two_of_even hk]

/-- For a pair `s` of `J`, the two words of the even/odd data at the index `s.1.length` are `s.1`
and `s.2`. -/
theorem ofEvenOdd_word_of_mem_J {s : List Bool × List Bool} (hs : s ∈ J) :
    ((ofEvenOdd h φX φG φE).word s.1.length).1.toList = s.1 ∧
      ((ofEvenOdd h φX φG φE).word s.1.length).2.toList = s.2 := by
  have hk := h.odd_J s hs
  have hword : (((ofEvenOdd h φX φG φE).word s.1.length).1.toList,
      ((ofEvenOdd h φX φG φE).word s.1.length).2.toList) = s := by
    refine (h.existsUnique_J (s.1.length / 2)).unique
      ⟨ofEvenOdd_word_mem_of_odd h φX φG φE hk, ?_⟩
      ⟨hs, (Nat.two_mul_div_two_add_one_of_odd hk).symm⟩
    rw [List.Vector.toList_length, Nat.two_mul_div_two_add_one_of_odd hk]
  exact Prod.ext_iff.1 hword

end EvenOdd

end Data

/-- A global `n`-approximation: a finite sequence of naturals of length `n` at each word of
length `n`, approximating the parameter of the point at that word, and at each edge position of
level `n`, approximating the parameter of the edge at that position. -/
@[ext]
structure GlobalApproximation (n : ℕ) where
  /-- The sequence approximating the parameter of the point at each word. -/
  point : List.Vector Bool n → List.Vector ℕ n
  /-- The sequence approximating the parameter of the edge at each edge position. -/
  edge : EdgeIndex n → List.Vector ℕ n

namespace GlobalApproximation

variable {n m l : ℕ}

/-- There are countably many global `n`-approximations, and hence countably many global
approximations of all levels (`Σ n, GlobalApproximation n`). -/
instance instCountable (n : ℕ) : Countable (GlobalApproximation n) :=
  Function.Injective.countable (f := fun p : GlobalApproximation n => (p.point, p.edge))
    fun _ _ h => GlobalApproximation.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- There is exactly one global `0`-approximation. -/
instance : Unique (GlobalApproximation 0) where
  default := ⟨fun _ => List.Vector.nil, isEmptyElim⟩
  uniq _ := GlobalApproximation.ext (funext fun _ => List.Vector.eq_nil _) (funext isEmptyElim)

/-- The global `n`-approximation read off from streams `f` at the words of length `n` and `g` at
the edge positions of level `n`: their initial segments of length `n`. -/
def truncate (f : List.Vector Bool n → ℕ → ℕ) (g : EdgeIndex n → ℕ → ℕ) :
    GlobalApproximation n where
  point s := List.Vector.ofFn fun j => f s j
  edge e := List.Vector.ofFn fun j => g e j

@[simp]
theorem toList_point_truncate (f : List.Vector Bool n → ℕ → ℕ) (g : EdgeIndex n → ℕ → ℕ)
    (s : List.Vector Bool n) :
    ((truncate f g).point s).toList = List.ofFn fun j : Fin n => f s j := by
  simp [truncate]

@[simp]
theorem toList_edge_truncate (f : List.Vector Bool n → ℕ → ℕ) (g : EdgeIndex n → ℕ → ℕ)
    (e : EdgeIndex n) :
    ((truncate f g).edge e).toList = List.ofFn fun j : Fin n => g e j := by
  simp [truncate]

/-- An `m`-approximation `q` extends an `n`-approximation `p` when `n ≤ m` and each sequence of
`p` is an initial segment of the sequences of `q` along extensions: `p.point s` of `q.point s'`
when the word `s` is a prefix of `s'`, and `p.edge e` of `q.edge e'` when the edge positions `e`,
`e'` have the same index and the tail of `e` is a prefix of that of `e'`. A *one-step extension*
of an `n`-approximation is an `(n + 1)`-approximation extending it. -/
def Extends (q : GlobalApproximation m) (p : GlobalApproximation n) : Prop :=
  n ≤ m ∧
    (∀ (s : List.Vector Bool n) (s' : List.Vector Bool m), s.toList <+: s'.toList →
      (p.point s).toList <+: (q.point s').toList) ∧
    ∀ (e : EdgeIndex n) (e' : EdgeIndex m), e.index = e'.index → e.tail <+: e'.tail →
      (p.edge e).toList <+: (q.edge e').toList

theorem extends_iff {q : GlobalApproximation m} {p : GlobalApproximation n} :
    q.Extends p ↔ n ≤ m ∧
      (∀ (s : List.Vector Bool n) (s' : List.Vector Bool m), s.toList <+: s'.toList →
        (p.point s).toList <+: (q.point s').toList) ∧
      ∀ (e : EdgeIndex n) (e' : EdgeIndex m), e.index = e'.index → e.tail <+: e'.tail →
        (p.edge e).toList <+: (q.edge e').toList :=
  Iff.rfl

section Extends

variable {r : GlobalApproximation l} {q : GlobalApproximation m} {p : GlobalApproximation n}

theorem Extends.le (h : q.Extends p) : n ≤ m :=
  h.1

theorem Extends.point_prefix (h : q.Extends p) {s : List.Vector Bool n}
    {s' : List.Vector Bool m} (hs : s.toList <+: s'.toList) :
    (p.point s).toList <+: (q.point s').toList :=
  h.2.1 s s' hs

theorem Extends.edge_prefix (h : q.Extends p) {e : EdgeIndex n} {e' : EdgeIndex m}
    (hk : e.index = e'.index) (ht : e.tail <+: e'.tail) :
    (p.edge e).toList <+: (q.edge e').toList :=
  h.2.2 e e' hk ht

/-- Every global approximation extends itself. -/
@[refl]
theorem Extends.refl (p : GlobalApproximation n) : p.Extends p := by
  refine ⟨le_rfl, fun s s' hs => ?_, fun e e' hk ht => ?_⟩
  · rw [List.Vector.toList_injective (hs.eq_of_length (by simp))]
  · have he : e = e' := by
      have h₁ := e.index_add_length_add_one
      have h₂ := e'.index_add_length_add_one
      exact EdgeIndex.ext hk (ht.eq_of_length (by omega))
    rw [he]

/-- Extension of global approximations is transitive. -/
theorem Extends.trans (hrq : r.Extends q) (hqp : q.Extends p) : r.Extends p := by
  have hnm := hqp.le
  have hml := hrq.le
  refine ⟨hnm.trans hml, fun s s'' hs => ?_, fun e e'' hk ht => ?_⟩
  · -- pass through the first `m` letters of `s''`
    let s' : List.Vector Bool m := ⟨s''.toList.take m, by simp; omega⟩
    have hss' : s.toList <+: s'.toList := by
      have := hs.take m
      rwa [List.take_of_length_le (by simpa using hnm)] at this
    exact (hqp.point_prefix hss').trans
      (hrq.point_prefix (List.take_prefix _ _))
  · -- pass through the edge position of level `m` with the same index and a truncated tail
    have h := e.index_add_length_add_one
    have h'' := e''.index_add_length_add_one
    let e' : EdgeIndex m := ⟨e.index, e''.tail.take (m - e.index - 1), by simp; omega⟩
    have hee' : e.tail <+: e'.tail := by
      have := ht.take (m - e.index - 1)
      rwa [List.take_of_length_le (by omega)] at this
    exact (hqp.edge_prefix (e' := e') rfl hee').trans
      (hrq.edge_prefix hk (List.take_prefix _ _))

end Extends

/-- In a chain of one-step extensions each level extends every earlier level. -/
theorem extends_of_le {p : ∀ n, GlobalApproximation n} (hext : ∀ n, (p (n + 1)).Extends (p n))
    {m n : ℕ} (h : m ≤ n) : (p n).Extends (p m) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact (hext n).trans ih

end GlobalApproximation

namespace Data

variable {X : Type*} (S : Data X) {n : ℕ}

/-- The streams `f` at the words of length `n` and `g` at the edge positions of level `n` form a
*local `n`-approximation* for `S` when, at each edge position `e = (k, t)`, the stream `g e`
parametrizes through `S.edge k` the pair of points parametrized by `f` at the two words of the
edge. -/
def IsLocalApproximation (f : List.Vector Bool n → ℕ → ℕ) (g : EdgeIndex n → ℕ → ℕ) : Prop :=
  ∀ e, S.edge e.index (g e) = (S.point (f (S.edgeWordFst e)), S.point (f (S.edgeWordSnd e)))

theorem isLocalApproximation_iff {f : List.Vector Bool n → ℕ → ℕ} {g : EdgeIndex n → ℕ → ℕ} :
    S.IsLocalApproximation f g ↔
      ∀ e, S.edge e.index (g e) = (S.point (f (S.edgeWordFst e)), S.point (f (S.edgeWordSnd e))) :=
  Iff.rfl

/-- The local `n`-approximations `(f, g)` for `S` that are compatible with the global
`n`-approximation `p` (its sequences are the initial segments of the streams), with the
equivalence relation `F` (all points `S.point (f s)` lie in one `F`-class), and with the set `Y`
(all these points lie in `Y`). -/
def localApproximations (p : GlobalApproximation n) (F : Setoid X) (Y : Set X) :
    Set ((List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)) :=
  {l | S.IsLocalApproximation l.1 l.2 ∧ GlobalApproximation.truncate l.1 l.2 = p ∧
    (∀ s s', F (S.point (l.1 s)) (S.point (l.1 s'))) ∧ ∀ s, S.point (l.1 s) ∈ Y}

variable {S} {p : GlobalApproximation n} {F F' : Setoid X} {Y Y' : Set X}

@[simp]
theorem mem_localApproximations_iff {l : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)} :
    l ∈ S.localApproximations p F Y ↔
      S.IsLocalApproximation l.1 l.2 ∧ GlobalApproximation.truncate l.1 l.2 = p ∧
        (∀ s s', F (S.point (l.1 s)) (S.point (l.1 s'))) ∧ ∀ s, S.point (l.1 s) ∈ Y :=
  Iff.rfl

/-- Shrinking the equivalence relation and the set shrinks the compatible local approximations. -/
theorem localApproximations_mono (hF : F ≤ F') (hY : Y ⊆ Y') :
    S.localApproximations p F Y ⊆ S.localApproximations p F' Y' :=
  fun _ ⟨hl, hp, hlF, hlY⟩ => ⟨hl, hp, fun s s' => hF (hlF s s'), fun s => hY (hlY s)⟩

/-- At level `0` there are no edges, and a local approximation is compatible with the unique
global `0`-approximation and every equivalence relation; it is compatible with `Y` when its
single point lies in `Y`. -/
theorem mem_localApproximations_zero_iff {p : GlobalApproximation 0}
    {l : (List.Vector Bool 0 → ℕ → ℕ) × (EdgeIndex 0 → ℕ → ℕ)} :
    l ∈ S.localApproximations p F Y ↔ S.point (l.1 List.Vector.nil) ∈ Y := by
  refine ⟨fun hl => hl.2.2.2 _, fun hl => ⟨isEmptyElim, Subsingleton.elim _ _, fun s s' => ?_,
    fun s => ?_⟩⟩
  · rw [List.Vector.eq_nil s, List.Vector.eq_nil s']
  · rwa [List.Vector.eq_nil s]

variable (S) in
/-- A global `n`-approximation `p` is *terminal* for `(F, Y)` when no one-step extension of `p`
has a compatible local approximation for `(F, Y)`. -/
def IsTerminal (p : GlobalApproximation n) (F : Setoid X) (Y : Set X) : Prop :=
  ∀ q : GlobalApproximation (n + 1), q.Extends p → S.localApproximations q F Y = ∅

theorem isTerminal_iff :
    S.IsTerminal p F Y ↔
      ∀ q : GlobalApproximation (n + 1), q.Extends p → S.localApproximations q F Y = ∅ :=
  Iff.rfl

/-- Terminality for `(F', Y')` passes to smaller `F` and `Y`. -/
theorem IsTerminal.mono (h : S.IsTerminal p F' Y') (hF : F ≤ F') (hY : Y ⊆ Y') :
    S.IsTerminal p F Y :=
  fun q hq => subset_empty_iff.1 (h q hq ▸ localApproximations_mono hF hY)

variable (S) in
/-- The global approximations, of all levels, that are terminal for `(F, Y)`. -/
def terminalSet (F : Setoid X) (Y : Set X) : Set (Σ n, GlobalApproximation n) :=
  {p | S.IsTerminal p.2 F Y}

@[simp]
theorem mem_terminalSet_iff {p : Σ n, GlobalApproximation n} :
    p ∈ S.terminalSet F Y ↔ S.IsTerminal p.2 F Y :=
  Iff.rfl

/-- Shrinking the equivalence relation and the set enlarges the terminal set. -/
theorem terminalSet_anti (hF : F ≤ F') (hY : Y ⊆ Y') :
    S.terminalSet F' Y' ⊆ S.terminalSet F Y :=
  fun _ hp => IsTerminal.mono hp hF hY

variable (S) in
/-- The points, at the first word of index `n`, of the local `n`-approximations compatible with
`p`, `F` and `Y`. -/
def fstPoints (p : GlobalApproximation n) (F : Setoid X) (Y : Set X) : Set X :=
  (fun l => S.point (l.1 (S.word n).1)) '' S.localApproximations p F Y

variable (S) in
/-- The points, at the second word of index `n`, of the local `n`-approximations compatible with
`p`, `F` and `Y`. -/
def sndPoints (p : GlobalApproximation n) (F : Setoid X) (Y : Set X) : Set X :=
  (fun l => S.point (l.1 (S.word n).2)) '' S.localApproximations p F Y

@[simp]
theorem mem_fstPoints_iff {a : X} :
    a ∈ S.fstPoints p F Y ↔ ∃ l ∈ S.localApproximations p F Y, S.point (l.1 (S.word n).1) = a :=
  Iff.rfl

@[simp]
theorem mem_sndPoints_iff {a : X} :
    a ∈ S.sndPoints p F Y ↔ ∃ l ∈ S.localApproximations p F Y, S.point (l.1 (S.word n).2) = a :=
  Iff.rfl

theorem fstPoints_mono (hF : F ≤ F') (hY : Y ⊆ Y') : S.fstPoints p F Y ⊆ S.fstPoints p F' Y' :=
  image_mono (localApproximations_mono hF hY)

theorem sndPoints_mono (hF : F ≤ F') (hY : Y ⊆ Y') : S.sndPoints p F Y ⊆ S.sndPoints p F' Y' :=
  image_mono (localApproximations_mono hF hY)

/-- When the two words of index `n` agree, so do the two sets of points. -/
theorem sndPoints_eq_fstPoints (hw : (S.word n).2 = (S.word n).1) :
    S.sndPoints p F Y = S.fstPoints p F Y := by
  simp only [sndPoints, fstPoints, hw]

/-- At level `0`, the points of the compatible local approximations are the parametrized points
of `Y`. -/
@[simp]
theorem fstPoints_zero (p : GlobalApproximation 0) :
    S.fstPoints p F Y = Y ∩ range S.point := by
  ext a
  refine ⟨?_, fun ⟨ha, z, hz⟩ => ?_⟩
  · rintro ⟨l, hl, rfl⟩
    rw [List.Vector.eq_nil (S.word 0).1]
    exact ⟨mem_localApproximations_zero_iff.1 hl, _, rfl⟩
  · refine ⟨(fun _ => z, isEmptyElim), mem_localApproximations_zero_iff.2 (hz ▸ ha), hz⟩

/-! ### Gluing two local approximations along an edge -/

section Glue

/-- Miller's gluing of two local `n`-approximations `l₀` and `l₁` along the stream `z`: the
streams of the glued `(n + 1)`-approximation at a word `s ++ [i]` and at an edge position with
tail `t ++ [i]` are those of `lᵢ` at `s` and `t`, and its stream at the edge position of index `n`
is `z`. -/
private def glue (l₀ l₁ : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)) (z : ℕ → ℕ) :
    (List.Vector Bool (n + 1) → ℕ → ℕ) × (EdgeIndex (n + 1) → ℕ → ℕ) :=
  (fun s =>
      (bif s.toList.getLast (List.ne_nil_of_length_eq_add_one s.toList_length) then l₁ else l₀).1
        ⟨s.toList.dropLast, by simp⟩,
    fun e => if h : e.tail = [] then z else
      (bif e.tail.getLast h then l₁ else l₀).2 ⟨e.index, e.tail.dropLast, by
        have := e.index_add_length_add_one
        have : e.tail.length ≠ 0 := by simpa using h
        simp only [List.length_dropLast]
        omega⟩)

variable {l₀ l₁ : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)} {z : ℕ → ℕ}

private theorem glue_fst_of_toList_eq {s : List.Vector Bool n} {i : Bool}
    {s' : List.Vector Bool (n + 1)} (hs : s'.toList = s.toList ++ [i]) :
    (glue l₀ l₁ z).1 s' = (bif i then l₁ else l₀).1 s := by
  obtain ⟨s', hs'⟩ := s'
  simp only [List.Vector.toList_mk] at hs
  subst hs
  simp only [glue, List.Vector.toList_mk, List.getLast_concat, List.dropLast_concat,
    List.Vector.mk_toList]

private theorem glue_snd_of_tail_eq_nil {e : EdgeIndex (n + 1)} (he : e.tail = []) :
    (glue l₀ l₁ z).2 e = z := by
  simp [glue, he]

private theorem glue_snd_of_tail_eq {e : EdgeIndex n} {i : Bool} {e' : EdgeIndex (n + 1)}
    (ht : e'.tail = e.tail ++ [i]) :
    (glue l₀ l₁ z).2 e' = (bif i then l₁ else l₀).2 e := by
  obtain ⟨k', t', h'⟩ := e'
  simp only at ht
  subst ht
  -- the index is determined by the level and the length of the tail
  obtain rfl : k' = e.index := by
    have := e.index_add_length_add_one
    simp only [List.length_append, List.length_singleton] at h'
    omega
  simp only [glue, List.append_eq_nil_iff, List.cons_ne_self, and_false, ↓reduceDIte,
    List.getLast_concat, List.dropLast_concat]

/-- Every stream of the glued approximation at a word is a stream of `l₀` or of `l₁`. -/
private theorem exists_glue_fst_eq (s' : List.Vector Bool (n + 1)) :
    ∃ (s : List.Vector Bool n) (i : Bool), (glue l₀ l₁ z).1 s' = (bif i then l₁ else l₀).1 s :=
  ⟨⟨s'.toList.dropLast, by simp⟩, _, glue_fst_of_toList_eq
    (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one s'.toList_length)).symm⟩

/-- If `l₀` and `l₁` are compatible with `p`, `F` and `Y`, the initial segments of the glued
approximation form a one-step extension of `p`. -/
private theorem truncate_glue_extends (h₀ : l₀ ∈ S.localApproximations p F Y)
    (h₁ : l₁ ∈ S.localApproximations p F Y) :
    (GlobalApproximation.truncate (glue l₀ l₁ z).1 (glue l₀ l₁ z).2).Extends p := by
  have hp (i : Bool) : GlobalApproximation.truncate (bif i then l₁ else l₀).1
      (bif i then l₁ else l₀).2 = p := by
    cases i
    exacts [h₀.2.1, h₁.2.1]
  refine ⟨n.le_succ, fun s s' hs => ?_, fun e e' _ ht => ?_⟩
  · -- `s'` is `s ++ [i]`, and the glued streams at `s'` are those of `lᵢ` at `s`
    obtain ⟨r, hr⟩ := hs
    have hlen : r.length = 1 := by
      have := congrArg List.length hr
      simp only [List.length_append, List.Vector.toList_length] at this
      omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hlen
    rw [← hp i, GlobalApproximation.toList_point_truncate,
      GlobalApproximation.toList_point_truncate, glue_fst_of_toList_eq hr.symm, List.ofFn_succ']
    simp
  · -- likewise the tail of `e'` is that of `e` followed by one letter `i`
    obtain ⟨r, hr⟩ := ht
    have hlen : r.length = 1 := by
      have := congrArg List.length hr
      have := e.index_add_length_add_one
      have := e'.index_add_length_add_one
      simp only [List.length_append] at *
      omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hlen
    rw [← hp i, GlobalApproximation.toList_edge_truncate,
      GlobalApproximation.toList_edge_truncate, glue_snd_of_tail_eq hr.symm,
      List.ofFn_succ']
    simp

/-- If `l₀` and `l₁` are local approximations compatible with `p`, `F` and `Y`, and `z` parametrizes
through `S.edge n` the pair of the point of `l₀` at the first word of index `n` and the point of
`l₁` at the second, then the glued approximation is a local approximation. -/
private theorem isLocalApproximation_glue (h₀ : l₀ ∈ S.localApproximations p F Y)
    (h₁ : l₁ ∈ S.localApproximations p F Y)
    (hz : S.edge n z = (S.point (l₀.1 (S.word n).1), S.point (l₁.1 (S.word n).2))) :
    S.IsLocalApproximation (glue l₀ l₁ z).1 (glue l₀ l₁ z).2 := by
  rintro ⟨k, t, hkt⟩
  rcases List.eq_nil_or_concat t with rfl | ⟨t, i, rfl⟩
  · -- the new edge, of index `n`
    obtain rfl : k = n := by simpa using hkt
    rw [glue_snd_of_tail_eq_nil rfl, hz, glue_fst_of_toList_eq (s := (S.word k).1) (i := false)
      (by simp), glue_fst_of_toList_eq (s := (S.word k).2) (i := true) (by simp), Bool.cond_false,
      Bool.cond_true]
  · -- an old edge, copied from `lᵢ`
    have hkt' : k + t.length + 1 = n := by simp at hkt; omega
    let e : EdgeIndex n := ⟨k, t, hkt'⟩
    rw [glue_snd_of_tail_eq (e := e) (i := i) (by simp [e]),
      glue_fst_of_toList_eq (s := S.edgeWordFst e) (i := i) (by simp [e]),
      glue_fst_of_toList_eq (s := S.edgeWordSnd e) (i := i) (by simp [e])]
    cases i
    exacts [h₀.1 e, h₁.1 e]

/-- **Gluing along an edge** (Miller, proofs of Lemmas 6 and 8). Let `l₀` and `l₁` be local
`n`-approximations compatible with `p`, `F` and `Y`. If the point of `l₀` at the first word of
index `n` and the point of `l₁` at the second are joined by an edge of index `n` and are
`F`-related, then some one-step extension of `p` has a compatible local approximation for
`(F, Y)`. -/
theorem exists_extends_localApproximations_nonempty
    {l₀ l₁ : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)}
    (h₀ : l₀ ∈ S.localApproximations p F Y) (h₁ : l₁ ∈ S.localApproximations p F Y)
    (hedge : (S.point (l₀.1 (S.word n).1), S.point (l₁.1 (S.word n).2)) ∈ range (S.edge n))
    (hF : F (S.point (l₀.1 (S.word n).1)) (S.point (l₁.1 (S.word n).2))) :
    ∃ q : GlobalApproximation (n + 1), q.Extends p ∧ (S.localApproximations q F Y).Nonempty := by
  obtain ⟨z, hz⟩ := hedge
  set a₀ := S.point (l₀.1 (S.word n).1)
  -- every point of the glued approximation is a point of `l₀` or of `l₁`, so it lies in `Y` and
  -- is `F`-related to `a₀`
  have hrel (s' : List.Vector Bool (n + 1)) :
      F (S.point ((glue l₀ l₁ z).1 s')) a₀ ∧ S.point ((glue l₀ l₁ z).1 s') ∈ Y := by
    obtain ⟨s, i, hs⟩ := exists_glue_fst_eq (l₀ := l₀) (l₁ := l₁) (z := z) s'
    rw [hs]
    cases i
    · exact ⟨h₀.2.2.1 _ _, h₀.2.2.2 _⟩
    · exact ⟨F.trans (h₁.2.2.1 _ _) (F.symm hF), h₁.2.2.2 _⟩
  exact ⟨_, truncate_glue_extends h₀ h₁, glue l₀ l₁ z, isLocalApproximation_glue h₀ h₁ hz, rfl,
    fun s s' => F.trans (hrel s).1 (F.symm (hrel s').1), fun s => (hrel s).2⟩

/-- **Miller's Lemma 6.** Suppose the two words of index `n` agree and the edges of index `n`
cover the graph `G`. If `p` is terminal for `(F, Y)`, then the points at the word of index `n` of
the local `n`-approximations compatible with `p`, `F` and `Y` form a set independent for `F ∩ G`. -/
theorem IsTerminal.isIndependent_fstPoints (h : S.IsTerminal p F Y)
    (hw : (S.word n).2 = (S.word n).1) {G : SetRel X X} (hG : G ⊆ range (S.edge n)) :
    SetRel.IsIndependent {q ∈ G | F q.1 q.2} (S.fstPoints p F Y) := by
  refine SetRel.isIndependent_iff.2 fun a ha b hb hab => ?_
  obtain ⟨l₀, h₀, rfl⟩ := ha
  obtain ⟨l₁, h₁, rfl⟩ := (sndPoints_eq_fstPoints hw).symm ▸ hb
  obtain ⟨q, hq, l, hl⟩ := exists_extends_localApproximations_nonempty h₀ h₁ (hG hab.1) hab.2
  exact (h q hq).subset hl

/-- **Miller's Lemma 8.** Let `E ≤ F` be equivalence relations and suppose the edges of index `n`
cover the graph of `E`. If `p` is terminal for `(F, Y)`, then no `E`-class meets both the points
at the first word of index `n` and those at the second word, of the local `n`-approximations
compatible with `p`, `F` and `Y`. -/
theorem IsTerminal.disjoint_image_quotientMk (h : S.IsTerminal p F Y) {E : Setoid X}
    (hE : {q : X × X | E q.1 q.2} ⊆ range (S.edge n)) (hEF : E ≤ F) :
    Disjoint (Quotient.mk E '' S.fstPoints p F Y) (Quotient.mk E '' S.sndPoints p F Y) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨l₀, h₀, rfl⟩, rfl⟩ ⟨_, ⟨l₁, h₁, rfl⟩, hab⟩
  have hab : E (S.point (l₀.1 (S.word n).1)) (S.point (l₁.1 (S.word n).2)) :=
    E.symm (Quotient.exact hab)
  obtain ⟨q, hq, l, hl⟩ := exists_extends_localApproximations_nonempty h₀ h₁ (hE hab) (hEF hab)
  exact (h q hq).subset hl

end Glue

end Data

end TauCeti.LocalGZero
