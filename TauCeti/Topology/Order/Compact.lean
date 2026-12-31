/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Order.Compact

/-!
# Boundary extrema on compact sets

A continuous function on a nonempty compact set attains an extremum on the frontier when
interior local extrema are excluded. On a connected noncompact space, transferring every
frontier upper bound to the whole compact set also gives a maximum on the frontier, assuming
continuity there.

A sequence of continuous functions on a compact set is uniformly bounded above as soon as each
point has a neighbourhood on which the functions are eventually bounded above
(`IsCompact.exists_forall_le_of_eventually_nhds`): finitely many such neighbourhoods cover the set,
and each of the finitely many earlier functions is bounded on the compact set. Likewise, bounds on
a subset of a compact set that hold for all large indices extend to all indices
(`IsCompact.exists_forall_le_of_eventually`). A finite family of
functions continuous on a compact set has a common upper bound
(`IsCompact.exists_forall_le_of_finite_continuousOn`).

A function continuous on a compact set `K` attains on `K` its maximum over the whole space if every
point is moved into `K` by a period of the function
(`IsCompact.exists_forall_ge_of_forall_exists_add_mem_periodic`). This applies to a continuous
function on `ℂ` periodic under a lattice, with `K` a closed fundamental parallelogram.

A function continuous on a compact set and less than `c` on it is less than some `b < c` there,
which may be chosen above any given `a < c` (`IsCompact.exists_mem_Ioo_forall_lt`).

A function continuous on an open set containing the product `K × S` of two compact sets and
strictly above `a` on it stays strictly above some `b > a` on a whole tube `U × S` around it
(`IsCompact.exists_isOpen_forall_lt_of_forall_lt`): a minimum over the compact product separates
it from `a`, and the tube lemma `generalized_tube_lemma` widens `K` to an open set `U`.

A compactly supported function on a linear order without maximum vanishes eventually along
`atTop` (`HasCompactSupport.eventuallyEq_zero_atTop`), since `atTop ≤ cocompact`.

In a linear order whose closed intervals are compact, such as `ℝ` or `ℤ`, a family tends to
`atBot`, to a point or to `atTop` along every ultrafilter
(`Ultrafilter.tendsto_atBot_or_nhds_or_atTop`): if it does not tend to `atBot` or `atTop`, the
ultrafilter eventually lies in a closed interval, where it converges by compactness.

In a nonempty compact linear order whose closed rays are closed, every set, including the empty
set, has a least upper bound (`TauCeti.exists_isLUB_of_compactSpace`), the least element of its
closed set of upper bounds.

A compact topology on a linear order that is finer than the order topology is equal to it
(`TauCeti.orderTopology_of_le_preorderTopology`), since the order topology is Hausdorff.

An order-connected subset of a preorder whose closed intervals are compact also has compact closed
intervals (`Set.OrdConnected.compactIccSpace`), since its closed intervals are those of the ambient
order between its points.

A curve on a closed ray `(-∞, T]` or `[T, ∞)` with a limit at the open end traces, together with
that limit, a compact set (`ContinuousOn.isCompact_insert_image_Iic`,
`ContinuousOn.isCompact_insert_image_Ici`).
-/

public section

open Filter Set Topology

/-- If the closed intervals of a preorder `X` are compact, so are those of an order-connected subset
of `X`. -/
instance Set.OrdConnected.compactIccSpace {X : Type*} [TopologicalSpace X] [Preorder X]
    [CompactIccSpace X] {s : Set X} [s.OrdConnected] : CompactIccSpace s where
  isCompact_Icc {a b} := by
    rw [Subtype.isCompact_iff, image_subtypeVal_Icc]
    exact isCompact_Icc

/-- If every interior point of a compact set is forbidden from being a local maximum, then a
continuous function on the compact set has a maximum point on the frontier. -/
theorem IsCompact.exists_mem_frontier_isMaxOn_of_forall_mem_interior_not_isLocalMax {X β : Type*}
    [TopologicalSpace X] [TopologicalSpace β] [LinearOrder β] [ClosedIciTopology β] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → β} (hcont : ContinuousOn f K)
    (hnot : ∀ ⦃x⦄, x ∈ interior K → ¬ IsLocalMax f x) :
    ∃ x ∈ frontier K, IsMaxOn f K x := by
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨x, ?_, hxmax⟩
  rw [frontier]
  refine ⟨subset_closure hxK, ?_⟩
  intro hxint
  exact hnot hxint (hxmax.isLocalMax (mem_interior_iff_mem_nhds.mp hxint))

/-- If every interior point of a compact set is forbidden from being a local minimum, then a
continuous function on the compact set has a minimum point on the frontier. -/
theorem IsCompact.exists_mem_frontier_isMinOn_of_forall_mem_interior_not_isLocalMin {X β : Type*}
    [TopologicalSpace X] [TopologicalSpace β] [LinearOrder β] [ClosedIicTopology β] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → β} (hcont : ContinuousOn f K)
    (hnot : ∀ ⦃x⦄, x ∈ interior K → ¬ IsLocalMin f x) :
    ∃ x ∈ frontier K, IsMinOn f K x := by
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨x, ?_, hxmin⟩
  rw [frontier]
  refine ⟨subset_closure hxK, ?_⟩
  intro hxint
  exact hnot hxint (hxmin.isLocalMin (mem_interior_iff_mem_nhds.mp hxint))

/-- If a function is continuous on the frontier of a nonempty compact set and every frontier
upper bound also bounds the whole set, then the function attains a maximum on the frontier. -/
theorem IsCompact.exists_mem_frontier_isMaxOn_of_le_frontier {X β : Type*} [TopologicalSpace X]
    [T2Space X] [PreconnectedSpace X] [NoncompactSpace X] [LinearOrder β] [TopologicalSpace β]
    [ClosedIciTopology β] {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {f : X → β}
    (hcont : ContinuousOn f (frontier K))
    (hbound : ∀ {m : β}, (∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) →
      ∀ ⦃x⦄, x ∈ K → f x ≤ m) :
    ∃ x ∈ frontier K, IsMaxOn f K x := by
  have hfrsub : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hfrcompact : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hfrsub
  have hfrne : (frontier K).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h => noncompact_univ X (h ▸ hK)⟩
  obtain ⟨z, hzfr, hzmax⟩ := hfrcompact.exists_isMaxOn hfrne hcont
  exact ⟨z, hzfr, fun y hyK => hbound (fun w hw => hzmax hw) hyK⟩

/-- **Local eventual bounds on a compact set give one bound.** If each `g n` is continuous on the
compact set `C`, and each point of `C` has a neighbourhood on which the `g n` are eventually
bounded above by a common bound, then a single bound holds for all `g n` on all of `C`. -/
theorem IsCompact.exists_forall_le_of_eventually_nhds {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] [TopologicalSpace β] [ClosedIciTopology β] [Nonempty β] {C : Set X}
    (hC : IsCompact C) {g : ℕ → X → β} (hg : ∀ n, ContinuousOn (g n) C)
    (h : ∀ x ∈ C, ∃ U ∈ 𝓝 x, ∃ M, ∀ᶠ n in atTop, ∀ y ∈ U, g n y ≤ M) :
    ∃ M, ∀ n, ∀ y ∈ C, g n y ≤ M := by
  choose! U hU M hM using h
  -- Finitely many of the neighbourhoods `U x` cover `C`, and their bounds hold from some `N` on.
  obtain ⟨T, hTC, hCT⟩ := hC.elim_nhds_subcover U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all_finset T).2 fun x hx ↦ hM x (hTC x hx))
  obtain ⟨A, hA⟩ : BddAbove (M '' T) := (T.finite_toSet.image M).bddAbove
  -- Each of the finitely many earlier terms is bounded on `C`.
  obtain ⟨B, hB⟩ : BddAbove (⋃ n ∈ Iio N, g n '' C) :=
    (finite_Iio N).bddAbove_biUnion.2 fun n _ ↦ hC.bddAbove_image (hg n)
  refine ⟨max A B, fun n y hy ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB (mem_biUnion hn (mem_image_of_mem _ hy))).trans (le_max_right _ _)
  · obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hCT hy)
    exact ((hN n hn x hxT y hyx).trans (hA (mem_image_of_mem _ hxT))).trans (le_max_left _ _)

/-- **Eventual bounds extend to all indices.** If finitely many families `g n i`, `i ∈ s`, of
functions continuous on a compact set `L` are bounded above on a subset `K ⊆ L` by a common bound
for all large `n`, then a single bound holds on `K` for every `n`: each of the finitely many earlier
functions is bounded on `L`. -/
theorem IsCompact.exists_forall_le_of_eventually {X ι β : Type*} [TopologicalSpace X]
    [LinearOrder β] [TopologicalSpace β] [ClosedIciTopology β] [Nonempty β] {K L : Set X}
    (hL : IsCompact L) (hKL : K ⊆ L) {s : Set ι} (hs : s.Finite) {g : ℕ → ι → X → β}
    (hg : ∀ n, ∀ i ∈ s, ContinuousOn (g n i) L)
    (h : ∃ M, ∀ᶠ n in atTop, ∀ i ∈ s, ∀ y ∈ K, g n i y ≤ M) :
    ∃ M, ∀ n, ∀ i ∈ s, ∀ y ∈ K, g n i y ≤ M := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  obtain ⟨B, hB⟩ : BddAbove (⋃ q ∈ Iio N ×ˢ s, g q.1 q.2 '' L) :=
    ((finite_Iio N).prod hs).bddAbove_biUnion.2 fun q hq ↦ hL.bddAbove_image (hg q.1 q.2 hq.2)
  refine ⟨max A B, fun n i hi y hy ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB (mem_biUnion (show (n, i) ∈ Iio N ×ˢ s from ⟨hn, hi⟩)
      (mem_image_of_mem _ (hKL hy)))).trans (le_max_right _ _)
  · exact (hN n hn i hi y hy).trans (le_max_left _ _)

/-- A finite family of functions continuous on a compact set has a common upper bound. -/
theorem IsCompact.exists_forall_le_of_finite_continuousOn {X ι α : Type*} [TopologicalSpace X]
    [Finite ι] [LinearOrder α] [TopologicalSpace α] [ClosedIciTopology α] [Nonempty α]
    {K : Set X} (hK : IsCompact K) {f : ι → X → α} (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ M, ∀ x ∈ K, ∀ i, f i x ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_iUnion fun i ↦ hK.image_of_continuousOn (hf i)).bddAbove
  exact ⟨M, fun x hx i ↦ hM (mem_iUnion.2 ⟨i, mem_image_of_mem (f i) hx⟩)⟩

/-- A function continuous on a compact set `K` and less than `c` on it is less than some `b < c`
there, and `b` may be chosen above any `a < c`. -/
theorem IsCompact.exists_mem_Ioo_forall_lt {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] [DenselyOrdered α] {K : Set X} (hK : IsCompact K)
    {f : X → α} (hf : ContinuousOn f K) {a c : α} (hac : a < c) (hlt : ∀ x ∈ K, f x < c) :
    ∃ b ∈ Ioo a c, ∀ x ∈ K, f x < b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨b, hb⟩ := exists_between hac
    exact ⟨b, hb, by simp⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hf
  obtain ⟨b, hb, hbc⟩ := exists_between (max_lt hac (hlt x hx))
  exact ⟨b, ⟨(le_max_left _ _).trans_lt hb, hbc⟩, fun y hy ↦
    (isMaxOn_iff.1 hmax y hy).trans_lt ((le_max_right _ _).trans_lt hb)⟩

/-- **The tube lemma for a strict lower bound.** If `f` is continuous on an open set `D` and
`a < f` on `K × S ⊆ D`, for compact `K` and `S`, there are an open set `U ⊇ K` and `b > a` such
that `b < f (x, s)` for every `x ∈ U` and `s ∈ S`. -/
theorem IsCompact.exists_isOpen_forall_lt_of_forall_lt {Y Z α : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α]
    [DenselyOrdered α] [NoMaxOrder α] {K : Set Y} {S : Set Z} (hK : IsCompact K)
    (hS : IsCompact S) {f : Y × Z → α} {D : Set (Y × Z)} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hKS : K ×ˢ S ⊆ D) {a : α} (ha : ∀ p ∈ K ×ˢ S, a < f p) :
    ∃ U : Set Y, IsOpen U ∧ K ⊆ U ∧ ∃ b, a < b ∧ ∀ x ∈ U, ∀ s ∈ S, b < f (x, s) := by
  -- A lower bound `c > a` of `f` on `K × S`; then `f > b` on a tube `U × S`, for `a < b < c`.
  obtain ⟨c, hac, hc⟩ := (hK.prod hS).exists_forall_le' (hf.mono hKS) ha
  obtain ⟨b, hab, hbc⟩ := exists_between hac
  obtain ⟨U, S', hU, -, hKU, hSS', hUS'⟩ :=
    generalized_tube_lemma hK hS (hf.isOpen_inter_preimage hD (isOpen_Ioi (a := b)))
      fun p hp ↦ ⟨hKS hp, hbc.trans_le (hc p hp)⟩
  exact ⟨U, hU, hKU, b, hab, fun x hx s hs ↦ (hUS' (mk_mem_prod hx (hSS' hs))).2⟩

/-- A function continuous on a compact set `K` attains on `K` its maximum over the whole space when
every point `x` is moved into `K` by a period `c` of the function, `x + c ∈ K`. -/
theorem IsCompact.exists_forall_ge_of_forall_exists_add_mem_periodic {X β : Type*}
    [TopologicalSpace X] [Add X] [Nonempty X] [TopologicalSpace β] [LinearOrder β]
    [ClosedIciTopology β] {K : Set X} (hK : IsCompact K) {f : X → β} (hf : ContinuousOn f K)
    (hper : ∀ x, ∃ c, x + c ∈ K ∧ Function.Periodic f c) :
    ∃ y ∈ K, ∀ x, f x ≤ f y := by
  obtain ⟨c, hc, -⟩ := hper (Classical.arbitrary X)
  obtain ⟨y, hyK, hy⟩ := hK.exists_isMaxOn ⟨_, hc⟩ hf
  refine ⟨y, hyK, fun x ↦ ?_⟩
  obtain ⟨c, hc, hfc⟩ := hper x
  exact hfc x ▸ hy hc

/-- A compactly supported function on a linear order with no maximum vanishes eventually along
`atTop`. -/
theorem HasCompactSupport.eventuallyEq_zero_atTop {α M : Type*} [TopologicalSpace α]
    [LinearOrder α] [ClosedIciTopology α] [NoMaxOrder α] [Zero M] {f : α → M}
    (hf : HasCompactSupport f) : f =ᶠ[atTop] 0 :=
  (hasCompactSupport_iff_eventuallyEq.mp hf).filter_mono
    (atTop_le_cocompact.trans cocompact_le_coclosedCompact)

/-- In a linear order whose closed intervals are compact, a family has a limit along every
ultrafilter in the two-point compactification: it tends to `atBot`, to a point, or to `atTop`. -/
theorem Ultrafilter.tendsto_atBot_or_nhds_or_atTop {ι α : Type*} [LinearOrder α]
    [TopologicalSpace α] [CompactIccSpace α] (l : Ultrafilter ι) (a : ι → α) :
    Tendsto a l atBot ∨ (∃ c, Tendsto a l (𝓝 c)) ∨ Tendsto a l atTop := by
  by_cases ht : Tendsto a l atTop
  · exact .inr (.inr ht)
  by_cases hb : Tendsto a l atBot
  · exact .inl hb
  -- Otherwise `a` eventually lies in a closed interval, which is compact.
  obtain ⟨c, hc⟩ := not_forall.1 (mt tendsto_atTop.2 ht)
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atBot.2 hb)
  have hab : Icc b c ∈ l.map a :=
    ((l.eventually_not.2 hb).and (l.eventually_not.2 hc)).mono fun _ h ↦
      ⟨(not_le.1 h.1).le, (not_le.1 h.2).le⟩
  obtain ⟨e, -, he⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map a) hab
  exact .inr (.inl ⟨e, by rwa [Ultrafilter.coe_map] at he⟩)

/-- A curve defined on a closed ray `(-∞, T]` of a linear order whose closed intervals are compact,
and converging as `t → -∞`, traces, together with its limit, a compact set. -/
theorem ContinuousOn.isCompact_insert_image_Iic {α Y : Type*} [LinearOrder α]
    [TopologicalSpace α] [CompactIccSpace α] [TopologicalSpace Y] {γ : α → Y} {T : α} {p : Y}
    (hγ : ContinuousOn γ (Iic T)) (hγp : Tendsto γ atBot (𝓝 p)) :
    IsCompact (insert p (γ '' Iic T)) := by
  classical
  have : Nonempty α := ⟨T⟩
  refine isCompact_of_finite_subcover fun U hUo hsU ↦ ?_
  -- A member `U i` of the cover contains `p`, hence the points `γ t` for `t ≤ a`.
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsU (mem_insert p _))
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hγp.eventually ((hUo i).mem_nhds hi))
  -- Finitely many members cover the rest, the image of the compact interval `[a, T]`.
  have hc : IsCompact (γ '' Icc a T) :=
    isCompact_Icc.image_of_continuousOn (hγ.mono Icc_subset_Iic_self)
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hUo
    ((image_mono Icc_subset_Iic_self).trans ((subset_insert _ _).trans hsU))
  refine ⟨insert i s, ?_⟩
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i s, hi⟩
  rcases le_total x a with hxa | hax
  · exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i s, ha x hxa⟩
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hs ⟨x, ⟨hax, hx⟩, rfl⟩)
    exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem hj, hxj⟩

/-- A curve defined on a closed ray `[T, ∞)` of a linear order whose closed intervals are compact,
and converging as `t → ∞`, traces, together with its limit, a compact set. -/
theorem ContinuousOn.isCompact_insert_image_Ici {α Y : Type*} [LinearOrder α]
    [TopologicalSpace α] [CompactIccSpace α] [TopologicalSpace Y] {γ : α → Y} {T : α} {p : Y}
    (hγ : ContinuousOn γ (Ici T)) (hγp : Tendsto γ atTop (𝓝 p)) :
    IsCompact (insert p (γ '' Ici T)) :=
  -- The ray `Ici T` of `α` is the ray `Iic T` of the order dual `αᵒᵈ`, where `atTop` is `atBot`.
  hγ.isCompact_insert_image_Iic (α := αᵒᵈ) (T := OrderDual.toDual T) hγp

namespace TauCeti

/-- In a nonempty compact linear order whose closed rays are closed sets, every set has a least
upper bound. In particular the empty set has one, the least element of the order. -/
theorem exists_isLUB_of_compactSpace {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [ClosedIicTopology α] [ClosedIciTopology α] [CompactSpace α] [Nonempty α] {s : Set α} :
    ∃ a, IsLUB s a := by
  obtain ⟨t, ht⟩ := isCompact_univ.exists_isGreatest (univ_nonempty (α := α))
  have hc : IsClosed (upperBounds s) := by
    rw [show upperBounds s = ⋂ a ∈ s, Ici a by ext; simp [upperBounds]]
    exact isClosed_biInter fun _ _ ↦ isClosed_Ici
  exact hc.isCompact.exists_isLeast ⟨t, fun a _ ↦ ht.2 (mem_univ a)⟩

/-- If the topology of a compact space with a linear order is finer than the order topology, then it
is the order topology. -/
theorem orderTopology_of_le_preorderTopology {α : Type*} [t : TopologicalSpace α] [LinearOrder α]
    [CompactSpace α] (h : t ≤ Preorder.topology α) : OrderTopology α := by
  -- Regard the identity as a map to a copy `β` of `α` with the order topology.
  obtain ⟨β, _, _, _, e, he⟩ : ∃ (β : Type _) (_ : TopologicalSpace β) (_ : LinearOrder β)
      (_ : OrderTopology β) (e : α ≃o β), Continuous e :=
    ⟨α, Preorder.topology α, _, @OrderTopology.mk _ (Preorder.topology α) _ rfl, .refl α,
      continuous_id_iff_le.2 h⟩
  exact ⟨(he.isClosedEmbedding e.injective).eq_induced.trans
    (e.strictMono.induced_topology_eq_preorder (ordConnected_range e))⟩

end TauCeti
