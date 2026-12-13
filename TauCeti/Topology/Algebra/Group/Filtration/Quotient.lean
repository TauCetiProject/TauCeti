/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.DerivedSeries.Quotient
public import TauCeti.Topology.Algebra.Group.Filtration.Outer
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Quotient filtrations

Let `F` be a filtration of a compact group `G` and `N` a closed normal subgroup. The quotient
filtration on `G ⧸ N` has step `F u ⊔ N / N` at `u`, the image of `F u` in `G ⧸ N`. It is closed
because `N` is compact, so that the projection `G → G ⧸ N` is a closed map. Compactness of `G`
gives this for every closed `N`, in particular for the closed derived subgroups and the pro-`p`
kernel, whose closedness is an instance.

Quotient filtrations are transitive: an isomorphism `(G ⧸ N) ⧸ D ≃ₜ* G ⧸ M` compatible with the
projections from `G` is filtered for every index set. A filtered isomorphism carrying `N` onto `N'`
induces a filtered isomorphism of the quotients. Since every continuous isomorphism carries the
closed derived series and the pro-`p` kernel onto their counterparts, every filtered isomorphism
induces filtered isomorphisms of the solvable quotients `G^n` and of the maximal pro-`p`
quotients. These descend to outer classes, and for a filtration compared with itself they give
homomorphisms of the groups of outer filtered automorphisms.

## Main definitions

* `TauCeti.GroupFiltration.quotient`: the quotient filtration `(G ⧸ N)(u) = G(u)·N/N`.
* `TauCeti.FilteredEquiv.quotientCongr`, `TauCeti.FilteredEquiv.solvableQuotientCongr`,
  `TauCeti.FilteredEquiv.maximalProPQuotientCongr`: the induced filtered isomorphisms of
  quotients.
* `TauCeti.FilteredOut.quotientMap`, `TauCeti.FilteredOut.solvableQuotientMap`,
  `TauCeti.FilteredOut.maximalProPQuotientMap`: the induced maps of outer filtered
  isomorphisms, with the homomorphisms `TauCeti.FilteredOut.quotientHom`,
  `TauCeti.FilteredOut.solvableQuotientHom` and `TauCeti.FilteredOut.maximalProPQuotientHom`
  for a filtration compared with itself.

## Main results

* `TauCeti.GroupFiltration.mk_mem_quotient_iff`: the class of `x` lies in `(G ⧸ N)(u)` exactly
  when `x ∈ G(u) ⊔ N`.
* `TauCeti.GroupFiltration.quotient_eq_bot_iff`: a step of the quotient filtration is trivial
  exactly when the step of `F` lies in `N`.
* `TauCeti.GroupFiltration.isFiltered_quotient_quotient`: transitivity of quotient filtrations,
  with `TauCeti.GroupFiltration.isFiltered_quotientQuotientContinuousMulEquiv` for
  `(G ⧸ N) ⧸ (M ⧸ N) ≅ G ⧸ M` and `TauCeti.GroupFiltration.isFiltered_iteratedEquiv` for the
  iterated solvable quotients `(G^n)^m ≅ G^m`.
* `TauCeti.GroupFiltration.map_transition_quotient`: the transition maps `G^n → G^m` carry each
  step onto the corresponding step.
* `TauCeti.IsFiltered.quotient`: a filtered isomorphism induces filtered isomorphisms of
  quotients.

## References

* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, §2.
-/

public section

open QuotientGroup

namespace TauCeti

variable {G H K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

namespace GroupFiltration

variable (F : GroupFiltration G) (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)]

/-- The quotient filtration on `G ⧸ N`, whose step at `u` is the image of `F u`. -/
def quotient : GroupFiltration (G ⧸ N) where
  toFun u := (F u).map (mk' N)
  antitone' _ _ h := Subgroup.map_mono (F.antitone h)
  isClosed' u := haveI := F.isClosed u; isClosed_map_mk' N (F u)
  normal' u := (inferInstance : (F u).Normal).map _ (mk'_surjective N)

/-- The step of the quotient filtration at `u` is the image of the step of `F` at `u`. -/
theorem quotient_apply (u : ℝ) : F.quotient N u = (F u).map (mk' N) :=
  (rfl)

/-- The preimage in `G` of a step of the quotient filtration is the step of `F` joined with
`N`. -/
theorem comap_quotient (u : ℝ) : (F.quotient N u).comap (mk' N) = F u ⊔ N := by
  rw [quotient_apply, Subgroup.comap_map_eq, ker_mk']

/-- The class of `x` lies in a step of the quotient filtration exactly when `x` lies in the step
of `F` joined with `N`. -/
@[simp]
theorem mk_mem_quotient_iff {u : ℝ} {x : G} : (x : G ⧸ N) ∈ F.quotient N u ↔ x ∈ F u ⊔ N := by
  rw [← comap_quotient, Subgroup.mem_comap, mk'_apply]

/-- A step of the quotient filtration is trivial exactly when the step of `F` lies in `N`. -/
theorem quotient_eq_bot_iff {u : ℝ} : F.quotient N u = ⊥ ↔ F u ≤ N := by
  rw [quotient_apply, Subgroup.map_eq_bot_iff, ker_mk']

variable {N}

/-- The image of a step of the quotient filtration under a homomorphism `f` out of `G ⧸ N` is the
image of the step of `F` under any homomorphism `ψ` that agrees with `f` on classes. -/
theorem map_quotient_eq_map {L : Type*} [Group L] (f : G ⧸ N →* L) (ψ : G →* L)
    (hf : ∀ x : G, f x = ψ x) (u : ℝ) : (F.quotient N u).map f = (F u).map ψ := by
  rw [quotient_apply, Subgroup.map_map]
  exact congrArg (Subgroup.map · (F u))
    (MonoidHom.ext fun x ↦ by rw [MonoidHom.comp_apply, mk'_apply, hf])

/-- Transitivity of quotient filtrations: an isomorphism `(G ⧸ N) ⧸ D ≃ₜ* G ⧸ M` that sends the
class of the class of every `x : G` to the class of `x` is filtered for every set of indices. -/
theorem isFiltered_quotient_quotient {D : Subgroup (G ⧸ N)} [D.Normal] [IsClosed (D : Set (G ⧸ N))]
    {M : Subgroup G} [M.Normal] [IsClosed (M : Set G)] {S : Set ℝ}
    (e : (G ⧸ N) ⧸ D ≃ₜ* G ⧸ M) (he : ∀ x : G, e ((x : G ⧸ N) : (G ⧸ N) ⧸ D) = x) :
    IsFiltered ((F.quotient N).quotient D) (F.quotient M) S e := by
  refine isFiltered_iff_map_eq.mpr fun u _ ↦ ?_
  rw [map_quotient_eq_map _ _ (e.toMulEquiv.toMonoidHom.comp (mk' D)) (fun _ ↦ rfl),
    F.map_quotient_eq_map _ (mk' M) he, quotient_apply]

/-- Quotient filtrations are transitive: for `N ≤ M`, the third isomorphism theorem
`(G ⧸ N) ⧸ (M ⧸ N) ≃ₜ* G ⧸ M` is filtered on every set of indices. -/
theorem isFiltered_quotientQuotientContinuousMulEquiv {M : Subgroup G} [M.Normal]
    [IsClosed (M : Set G)] (h : N ≤ M) {S : Set ℝ} :
    IsFiltered ((F.quotient N).quotient (M.map (mk' N))) (F.quotient M) S
      (Subgroup.quotientQuotientContinuousMulEquiv N M h) :=
  F.isFiltered_quotient_quotient _ (Subgroup.quotientQuotientContinuousMulEquiv_mk N M h)

/-- The transition map `G^n → G^m`, for `m ≤ n`, carries each step of the quotient filtration
on `G^n` onto the corresponding step on `G^m`. -/
theorem map_transition_quotient {m n : ℕ} (h : m ≤ n) (u : ℝ) :
    (F.quotient (closedDerivedSeries G n) u).map
        (SolvableQuotient.transition G h : SolvableQuotient G n →* SolvableQuotient G m) =
      F.quotient (closedDerivedSeries G m) u :=
  F.map_quotient_eq_map _ _ (SolvableQuotient.transition_mk G h) u

/-- The iterated solvable quotient `(G^n)^m ≅ G^m`, for `m ≤ n`, is filtered for the iterated
quotient filtration and the quotient filtration on `G^m`, on every set of indices. -/
theorem isFiltered_iteratedEquiv {m n : ℕ} (h : m ≤ n) {S : Set ℝ} :
    IsFiltered ((F.quotient (closedDerivedSeries G n)).quotient
        (closedDerivedSeries (SolvableQuotient G n) m))
      (F.quotient (closedDerivedSeries G m)) S (SolvableQuotient.iteratedEquiv G h) :=
  F.isFiltered_quotient_quotient _ fun x ↦ by simp

end GroupFiltration

variable {F : GroupFiltration G} {F' : GroupFiltration H} {F'' : GroupFiltration K} {S : Set ℝ}
  {N : Subgroup G} [N.Normal] [IsClosed (N : Set G)]
  {N' : Subgroup H} [N'.Normal] [IsClosed (N' : Set H)]
  {N'' : Subgroup K} [N''.Normal] [IsClosed (N'' : Set K)]

/-- A filtered isomorphism `e` induces a filtered isomorphism of quotients: an isomorphism
`G ⧸ N ≃ₜ* H ⧸ N'` sending the class of every `x` to the class of `e x` is filtered on the same
set of indices. -/
theorem IsFiltered.quotient {e : G ≃ₜ* H} (he : IsFiltered F F' S e) (e' : G ⧸ N ≃ₜ* H ⧸ N')
    (he' : ∀ x : G, e' x = e x) : IsFiltered (F.quotient N) (F'.quotient N') S e' := by
  refine isFiltered_iff_map_eq.mpr fun u hu ↦ ?_
  rw [F.map_quotient_eq_map _ ((mk' N').comp e.toMulEquiv.toMonoidHom) he', ← Subgroup.map_map,
    he.map_eq hu, GroupFiltration.quotient_apply]

namespace FilteredEquiv

/-- The filtered isomorphism of quotients induced by a filtered isomorphism carrying `N` onto
`N'`. -/
def quotientCongr (e : FilteredEquiv F F' S) (N : Subgroup G) (N' : Subgroup H) [N.Normal]
    [IsClosed (N : Set G)] [N'.Normal] [IsClosed (N' : Set H)]
    (h : N.map e.val.toMulEquiv.toMonoidHom = N') :
    FilteredEquiv (F.quotient N) (F'.quotient N') S :=
  ⟨e.val.quotientCongr N N' h, e.property.quotient _ fun x ↦ e.val.quotientCongr_mk N N' h x⟩

/-- The induced isomorphism of quotients is computed on classes by the original isomorphism. -/
@[simp]
theorem quotientCongr_mk (e : FilteredEquiv F F' S) (h : N.map e.val.toMulEquiv.toMonoidHom = N')
    (x : G) : (e.quotientCongr N N' h).val (x : G ⧸ N) = (e.val x : H ⧸ N') :=
  e.val.quotientCongr_mk N N' h x

/-- The filtered isomorphism of `n`-step solvable quotients induced by a filtered isomorphism. -/
def solvableQuotientCongr (e : FilteredEquiv F F' S) (n : ℕ) :
    FilteredEquiv (F.quotient (closedDerivedSeries G n)) (F'.quotient (closedDerivedSeries H n))
      S :=
  e.quotientCongr _ _ (e.val.map_closedDerivedSeries_eq n)

/-- The underlying isomorphism of `e.solvableQuotientCongr n` is
`e.val.solvableQuotientCongr n`. -/
@[simp]
theorem coe_solvableQuotientCongr (e : FilteredEquiv F F' S) (n : ℕ) :
    (e.solvableQuotientCongr n).val = e.val.solvableQuotientCongr n :=
  ContinuousMulEquiv.ext fun x ↦ QuotientGroup.induction_on x fun g ↦ by
    simp [solvableQuotientCongr]

/-- The induced isomorphisms of solvable quotients commute with the transition maps. -/
theorem transition_solvableQuotientCongr (e : FilteredEquiv F F' S) {m n : ℕ} (h : m ≤ n)
    (x : SolvableQuotient G n) :
    SolvableQuotient.transition H h ((e.solvableQuotientCongr n).val x) =
      (e.solvableQuotientCongr m).val (SolvableQuotient.transition G h x) :=
  QuotientGroup.induction_on x fun g ↦ by simp

/-- The filtered isomorphism of maximal pro-`p` quotients induced by a filtered isomorphism. -/
noncomputable def maximalProPQuotientCongr (p : ℕ) (e : FilteredEquiv F F' S) :
    FilteredEquiv (F.quotient (proPKernel p G)) (F'.quotient (proPKernel p H)) S :=
  e.quotientCongr _ _ (map_proPKernel_eq e.val)

/-- The underlying isomorphism of `e.maximalProPQuotientCongr p` is
`maximalProPQuotient.congr e.val`. -/
@[simp]
theorem coe_maximalProPQuotientCongr (p : ℕ) (e : FilteredEquiv F F' S) :
    (e.maximalProPQuotientCongr p).val = maximalProPQuotient.congr (p := p) e.val :=
  ContinuousMulEquiv.ext fun x ↦ QuotientGroup.induction_on x fun g ↦
    (e.quotientCongr_mk _ g).trans (maximalProPQuotient.congr_mk e.val g).symm

/-- Inducing on quotients commutes with composition. -/
theorem quotientCongr_trans (e : FilteredEquiv F F' S) (f : FilteredEquiv F' F'' S)
    (h : N.map e.val.toMulEquiv.toMonoidHom = N')
    (h' : N'.map f.val.toMulEquiv.toMonoidHom = N'') :
    (e.trans f).quotientCongr N N'' (e.map_trans_eq f h h') =
      (e.quotientCongr N N' h).trans (f.quotientCongr N' N'' h') :=
  Subtype.ext <| ContinuousMulEquiv.ext fun x ↦ QuotientGroup.induction_on x fun g ↦ by simp

/-- The identity induces the identity on quotients. -/
@[simp]
theorem quotientCongr_refl (h : N.map (refl F S).val.toMulEquiv.toMonoidHom = N) :
    (refl F S).quotientCongr N N h = refl (F.quotient N) S :=
  Subtype.ext <| ContinuousMulEquiv.ext fun x ↦ QuotientGroup.induction_on x fun g ↦ by simp

/-- Inducing on quotients commutes with inversion. -/
theorem quotientCongr_symm (e : FilteredEquiv F F' S)
    (h : N.map e.val.toMulEquiv.toMonoidHom = N') :
    e.symm.quotientCongr N' N
        (by rw [coe_symm]; exact (Subgroup.map_symm_eq_iff_map_eq _).mpr h) =
      (e.quotientCongr N N' h).symm :=
  Subtype.ext <| ContinuousMulEquiv.ext fun x ↦ QuotientGroup.induction_on x fun g ↦ by
    simp [ContinuousMulEquiv.eq_symm_apply]

/-- Postcomposing with an inner automorphism before passing to quotients amounts to
postcomposing with conjugation by the class of the same element. -/
theorem quotientCongr_trans_conj (e : FilteredEquiv F F' S) (g : H)
    (h : N.map e.val.toMulEquiv.toMonoidHom = N') :
    (e.trans (conj F' S g)).quotientCongr N N' (e.map_trans_eq _ h (map_conj_eq N' g)) =
      (e.quotientCongr N N' h).trans (conj (F'.quotient N') S (g : H ⧸ N')) :=
  Subtype.ext <| ContinuousMulEquiv.ext fun x ↦ QuotientGroup.induction_on x fun x ↦ by simp

end FilteredEquiv

namespace FilteredOut

/-- The map of outer filtered isomorphisms induced on quotients by subgroups that every filtered
isomorphism carries onto each other. -/
def quotientMap (N : Subgroup G) (N' : Subgroup H) [N.Normal] [IsClosed (N : Set G)] [N'.Normal]
    [IsClosed (N' : Set H)]
    (h : ∀ e : FilteredEquiv F F' S, N.map e.val.toMulEquiv.toMonoidHom = N') :
    FilteredOut F F' S → FilteredOut (F.quotient N) (F'.quotient N') S :=
  lift (fun e ↦ mk (e.quotientCongr N N' (h e))) fun e g ↦ by
    rw [e.quotientCongr_trans_conj g (h e), mk_trans_conj]

/-- The induced outer class is represented by the induced filtered isomorphism. -/
@[simp]
theorem quotientMap_mk
    (h : ∀ e : FilteredEquiv F F' S, N.map e.val.toMulEquiv.toMonoidHom = N')
    (e : FilteredEquiv F F' S) : quotientMap N N' h (mk e) = mk (e.quotientCongr N N' (h e)) :=
  lift_mk _ _ e

/-- The induced maps of outer classes are compatible with composition. -/
theorem quotientMap_trans
    (h : ∀ e : FilteredEquiv F F' S, N.map e.val.toMulEquiv.toMonoidHom = N')
    (h' : ∀ e : FilteredEquiv F' F'' S, N'.map e.val.toMulEquiv.toMonoidHom = N'')
    (h'' : ∀ e : FilteredEquiv F F'' S, N.map e.val.toMulEquiv.toMonoidHom = N'')
    (a : FilteredOut F F' S) (b : FilteredOut F' F'' S) :
    quotientMap N N'' h'' (a.trans b) = (quotientMap N N' h a).trans (quotientMap N' N'' h' b) := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  obtain ⟨f, rfl⟩ := mk_surjective b
  simp only [mk_trans_mk, quotientMap_mk, e.quotientCongr_trans f (h e) (h' f)]

/-- The induced maps of outer classes are compatible with inversion. -/
theorem quotientMap_symm
    (h : ∀ e : FilteredEquiv F F' S, N.map e.val.toMulEquiv.toMonoidHom = N')
    (h' : ∀ e : FilteredEquiv F' F S, N'.map e.val.toMulEquiv.toMonoidHom = N)
    (a : FilteredOut F F' S) : quotientMap N' N h' a.symm = (quotientMap N N' h a).symm := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  simp only [symm_mk, quotientMap_mk, e.quotientCongr_symm (h e)]

/-- For a filtration compared with itself, passing to the quotient by a subgroup carried onto
itself by every filtered automorphism is a homomorphism of outer filtered automorphism
groups. -/
def quotientHom (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)]
    (h : ∀ e : FilteredEquiv F F S, N.map e.val.toMulEquiv.toMonoidHom = N) :
    FilteredOut F F S →* FilteredOut (F.quotient N) (F.quotient N) S where
  toFun := quotientMap N N h
  map_one' := by rw [← mk_refl, quotientMap_mk, FilteredEquiv.quotientCongr_refl, mk_refl]
  map_mul' a b := by
    obtain ⟨e, rfl⟩ := mk_surjective a
    obtain ⟨f, rfl⟩ := mk_surjective b
    simp only [mk_mul_mk, quotientMap_mk]
    exact congrArg mk (f.quotientCongr_trans e (h f) (h e))

/-- `quotientHom` is `quotientMap` on underlying functions. -/
@[simp]
theorem coe_quotientHom (h : ∀ e : FilteredEquiv F F S, N.map e.val.toMulEquiv.toMonoidHom = N) :
    ⇑(quotientHom N h) = quotientMap N N h :=
  (rfl)

/-- The map of outer filtered isomorphisms induced on `n`-step solvable quotients. -/
def solvableQuotientMap (n : ℕ) :
    FilteredOut F F' S → FilteredOut (F.quotient (closedDerivedSeries G n))
      (F'.quotient (closedDerivedSeries H n)) S :=
  quotientMap _ _ fun e ↦ e.val.map_closedDerivedSeries_eq n

/-- The induced outer class on `n`-step solvable quotients is represented by the induced
filtered isomorphism. -/
@[simp]
theorem solvableQuotientMap_mk (n : ℕ) (e : FilteredEquiv F F' S) :
    solvableQuotientMap n (mk e) = mk (e.solvableQuotientCongr n) :=
  quotientMap_mk _ e

/-- The induced maps of outer classes on `n`-step solvable quotients are compatible with
composition. -/
theorem solvableQuotientMap_trans (n : ℕ) (a : FilteredOut F F' S) (b : FilteredOut F' F'' S) :
    solvableQuotientMap n (a.trans b) = (solvableQuotientMap n a).trans (solvableQuotientMap n b) :=
  quotientMap_trans _ _ _ a b

/-- The induced maps of outer classes on `n`-step solvable quotients are compatible with
inversion. -/
theorem solvableQuotientMap_symm (n : ℕ) (a : FilteredOut F F' S) :
    solvableQuotientMap n a.symm = (solvableQuotientMap n a).symm :=
  quotientMap_symm _ _ a

/-- For a filtration compared with itself, the homomorphism of outer filtered automorphism groups
induced on `n`-step solvable quotients. -/
def solvableQuotientHom (n : ℕ) :
    FilteredOut F F S →*
      FilteredOut (F.quotient (closedDerivedSeries G n)) (F.quotient (closedDerivedSeries G n)) S :=
  quotientHom _ fun e ↦ e.val.map_closedDerivedSeries_eq n

/-- `solvableQuotientHom` is `solvableQuotientMap` on underlying functions. -/
@[simp]
theorem coe_solvableQuotientHom (n : ℕ) :
    ⇑(solvableQuotientHom (F := F) (S := S) n) = solvableQuotientMap n :=
  (rfl)

/-- The map of outer filtered isomorphisms induced on maximal pro-`p` quotients. -/
noncomputable def maximalProPQuotientMap (p : ℕ) :
    FilteredOut F F' S →
      FilteredOut (F.quotient (proPKernel p G)) (F'.quotient (proPKernel p H)) S :=
  quotientMap _ _ fun e ↦ map_proPKernel_eq e.val

/-- The induced outer class on maximal pro-`p` quotients is represented by the induced filtered
isomorphism. -/
@[simp]
theorem maximalProPQuotientMap_mk (p : ℕ) (e : FilteredEquiv F F' S) :
    maximalProPQuotientMap p (mk e) = mk (e.maximalProPQuotientCongr p) :=
  quotientMap_mk _ e

/-- The induced maps of outer classes on maximal pro-`p` quotients are compatible with
composition. -/
theorem maximalProPQuotientMap_trans (p : ℕ) (a : FilteredOut F F' S) (b : FilteredOut F' F'' S) :
    maximalProPQuotientMap p (a.trans b) =
      (maximalProPQuotientMap p a).trans (maximalProPQuotientMap p b) :=
  quotientMap_trans _ _ _ a b

/-- The induced maps of outer classes on maximal pro-`p` quotients are compatible with
inversion. -/
theorem maximalProPQuotientMap_symm (p : ℕ) (a : FilteredOut F F' S) :
    maximalProPQuotientMap p a.symm = (maximalProPQuotientMap p a).symm :=
  quotientMap_symm _ _ a

/-- For a filtration compared with itself, the homomorphism of outer filtered automorphism groups
induced on maximal pro-`p` quotients. -/
noncomputable def maximalProPQuotientHom (p : ℕ) :
    FilteredOut F F S →*
      FilteredOut (F.quotient (proPKernel p G)) (F.quotient (proPKernel p G)) S :=
  quotientHom _ fun e ↦ map_proPKernel_eq e.val

/-- `maximalProPQuotientHom` is `maximalProPQuotientMap` on underlying functions. -/
@[simp]
theorem coe_maximalProPQuotientHom (p : ℕ) :
    ⇑(maximalProPQuotientHom (F := F) (S := S) p) = maximalProPQuotientMap p :=
  (rfl)

end FilteredOut

end TauCeti
