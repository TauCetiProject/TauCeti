/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import TauCeti.Algebra.Colimit.Module
public import TauCeti.RingTheory.Pure.FinitePresentation
public import TauCeti.RingTheory.RingHom.Pure

/-!
# Purity and directed colimits

Pure (universally injective) linear maps (`LinearMap.IsPure`) are stable under directed colimits,
because tensor products commute with them. Conversely, every pure map is a directed colimit of
split injections.

The colimit statements use the conditions of `TauCeti.Algebra.Colimit.Module`: compatible maps
`φᵢ : Gᵢ → N` exhibit `N` as the colimit of a directed system `(Gᵢ)` when every element of `N` comes
from a stage and two elements of a stage with the same image in `N` become equal at a later stage.

## Main results

* `LinearMap.isPure_comp_of_colimit`: let `N` be the colimit of a directed system `(Gᵢ)`, and let
  `uᵢ : M → Gᵢ` be compatible pure maps; then the composites `M → Gᵢ → N` are pure.
* `Module.DirectLimit.isPure_map`: a directed colimit of pure maps is pure.
* `LinearMap.isPure_of_directed`: a map into the directed union of submodules `Nᵢ` is pure if
  each of its corestrictions `M → Nᵢ` is pure.
* `RingHom.isPure_algebraMap_of_directed`, `RingHom.isPure_algebraMap_of_forall_fg`: an algebra
  that is the directed union of subalgebras each pure over `R` is pure over `R`; in particular it
  is pure as soon as each of its finitely generated subalgebras is.
* `LinearMap.isPure_iff_exists_split_colimit`: a linear map is pure if and only if it is a
  directed colimit of split injections out of its source.

## Implementation notes

For the converse, let `f : M → N` be pure. A stage is a finite set `s ⊆ N` together with a
finitely generated module `K` of relations `(m, a) ∈ M × (N →₀ R)`, with `a` supported on `s` and
`f m + ∑ₙ aₙ • n = 0`. The module of the stage is `M × Rˢ` modulo `K`. The map from `M` into it has
finitely presented cokernel `Rˢ` modulo the image of `K`, and it is pure, because its composite
with the induced map to `N` is `f`. It therefore splits
(`LinearMap.isPure_iff_exists_retraction`). Adding generators and relations shows that `N` is the
colimit of these stages.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A,
  Lemme A.1.1.
* The Stacks Project, Section *Universally injective module maps*.
-/

public section

open TensorProduct

universe u v w

namespace LinearMap

variable {R : Type u} [CommRing R] {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

section Colimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module R (G i)] {t : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G (t · · ·)]
  {u : ∀ i, M →ₗ[R] G i} {φ : ∀ i, G i →ₗ[R] N}

/-- **A directed colimit of pure maps out of a fixed module is pure.** Let compatible maps
`φᵢ : Gᵢ → N` exhibit `N` as the colimit of a directed system `(Gᵢ)`, and let `uᵢ : M → Gᵢ` be
compatible pure maps. Then each composite `M → Gᵢ → N` is pure. -/
theorem isPure_comp_of_colimit (hu : ∀ i, (u i).IsPure)
    (htu : ∀ i j (h : i ≤ j), t i j h ∘ₗ u i = u j)
    (hφt : ∀ i j (h : i ≤ j) x, φ j (t i j h x) = φ i x)
    (hcover : ∀ x : N, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : G i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b) (i : ι) :
    (φ i ∘ₗ u i).IsPure := isPure_iff.mpr fun P _ _ x y hxy ↦ by
  rw [lTensor_comp, comp_apply, comp_apply] at hxy
  obtain ⟨j, hij, hj⟩ := TauCeti.DirectLimit.exists_lTensor_eq_of_lTensor_eq hφt hcover hker P hxy
  rw [← lTensor_comp_apply, ← lTensor_comp_apply, htu] at hj
  exact (hu j).lTensor_injective P hj

end Colimit

/-- **Purity passes to directed unions.** Let `N` be the directed union of submodules `Nᵢ`
containing the range of `f : M → N`. If each corestriction `M → Nᵢ` of `f` is pure, then `f` is
pure. -/
theorem isPure_of_directed {ι : Type*} [Nonempty ι] {f : M →ₗ[R] N} {N' : ι → Submodule R N}
    (hdir : Directed (· ≤ ·) N') (htop : ⨆ i, N' i = ⊤) (hle : ∀ i x, f x ∈ N' i)
    (hf : ∀ i, (f.codRestrict (N' i) (hle i)).IsPure) : f.IsPure := isPure_iff.mpr fun P _ _ ↦ by
  rw [lTensor_inj_iff_rTensor_inj, injective_iff_map_eq_zero]
  intro x hx
  -- `x` comes from a finitely generated submodule `M₀` of `M`, and its image in `N ⊗ P` vanishes
  -- already in `Q ⊗ P` for a finitely generated submodule `Q` containing `f(M₀)`.
  obtain ⟨M₀, hM₀, x₀, rfl⟩ := TensorProduct.exists_of_fg x
  have hfM₀ : (M₀.map f).subtype ∘ₗ f.submoduleMap M₀ = f ∘ₗ M₀.subtype :=
    LinearMap.ext fun _ ↦ rfl
  obtain ⟨Q, hfQ, hQ, hQ₀⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero (hM₀.map f)
    (t := (f.submoduleMap M₀).rTensor P x₀) (by
      rw [← rTensor_comp_apply, hfM₀, rTensor_comp_apply, hx])
  -- The finitely generated submodule `Q` lies in some `Nⱼ`, and `M → Nⱼ` is pure.
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (isCompactElement_iff_le_of_directed_sSup_le Q).mp
    ((Submodule.fg_iff_compact Q).mp hQ) (Set.range N') (Set.range_nonempty N')
    hdir.directedOn_range (by rw [sSup_range, htop]; exact le_top)
  have hcomp : f.codRestrict (N' j) (hle j) ∘ₗ M₀.subtype =
      Submodule.inclusion hj ∘ₗ Submodule.inclusion hfQ ∘ₗ f.submoduleMap M₀ :=
    LinearMap.ext fun _ ↦ rfl
  apply (hf j).rTensor_injective P
  rw [map_zero, ← rTensor_comp_apply, hcomp, rTensor_comp_apply, rTensor_comp_apply, hQ₀,
    map_zero]

section SplitColimit

variable (f : M →ₗ[R] N)

/-- A stage of the approximation of `f` by split injections: a finite set `s ⊆ N` of generators
and a finitely generated module `K` of relations `(m, a)` with `a` supported on `s` and
`f m + ∑ₙ aₙ • n = 0`. -/
private structure Stage where
  s : Finset N
  K : Submodule R (M × (N →₀ R))
  fg : K.FG
  le_ker : K ≤ ker (f.coprod (Finsupp.linearCombination R _root_.id))
  le_prod : K ≤ (⊤ : Submodule R M).prod (Finsupp.supported R R (s : Set N))

namespace Stage

variable {f}

private noncomputable instance : Preorder (Stage f) := Preorder.lift fun p ↦ (p.s, p.K)

private theorem le_def {p q : Stage f} : p ≤ q ↔ p.s ⊆ q.s ∧ p.K ≤ q.K := Iff.rfl

open Classical in
private instance : IsDirectedOrder (Stage f) where
  directed p q :=
    ⟨⟨p.s ∪ q.s, p.K ⊔ q.K, p.fg.sup q.fg, sup_le p.le_ker q.le_ker,
      sup_le (p.le_prod.trans (Submodule.prod_mono le_rfl (Finsupp.supported_mono (by simp))))
        (q.le_prod.trans (Submodule.prod_mono le_rfl (Finsupp.supported_mono (by simp))))⟩,
      le_def.mpr ⟨Finset.subset_union_left, le_sup_left⟩,
      le_def.mpr ⟨Finset.subset_union_right, le_sup_right⟩⟩

/-- The free module `Rˢ` on the generators of a stage. -/
private abbrev Free (p : Stage f) := ↥(p.s : Set N) →₀ R

/-- The inclusion of `M × Rˢ` into `M × (N →₀ R)`. -/
private noncomputable def incl (p : Stage f) : M × Free p →ₗ[R] M × (N →₀ R) :=
  LinearMap.prodMap LinearMap.id (Finsupp.lmapDomain R R (↑))

private theorem incl_injective (p : Stage f) : Function.Injective (incl p) :=
  Prod.map_injective.mpr ⟨Function.injective_id, Finsupp.mapDomain_injective Subtype.val_injective⟩

private theorem le_range_incl (p : Stage f) : p.K ≤ LinearMap.range (incl p) := by
  intro x hx
  have h : LinearMap.range (Finsupp.lmapDomain R R (Subtype.val : ↥(p.s : Set N) → N)) =
      Finsupp.supported R R (p.s : Set N) := by
    rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported,
      Set.image_univ, Subtype.range_coe]
  obtain ⟨a, ha⟩ := h.ge (p.le_prod hx).2
  exact ⟨(x.1, a), Prod.ext rfl ha⟩

/-- The relations of a stage, inside `M × Rˢ`. -/
private noncomputable def rel (p : Stage f) : Submodule R (M × Free p) :=
  p.K.comap (incl p)

private theorem rel_fg (p : Stage f) : (rel p).FG :=
  Submodule.fg_of_fg_map_injective _ (incl_injective p) <| by
    rw [rel, Submodule.map_comap_eq_of_le (le_range_incl p)]
    exact p.fg

/-- The module of a stage: `M × Rˢ` modulo the relations. -/
private abbrev Mod (p : Stage f) := (M × Free p) ⧸ rel p

/-- The map between the free modules of two stages. -/
private noncomputable def freeMap {p q : Stage f} (h : p ≤ q) : M × Free p →ₗ[R] M × Free q :=
  LinearMap.prodMap LinearMap.id
    (Finsupp.lmapDomain R R (Set.inclusion (Finset.coe_subset.mpr (le_def.mp h).1)))

private theorem incl_freeMap {p q : Stage f} (h : p ≤ q) (x : M × Free p) :
    incl q (freeMap h x) = incl p x := by
  simp [incl, freeMap, ← Finsupp.mapDomain_comp]

/-- The transition map between stages. -/
private noncomputable def trans {p q : Stage f} (h : p ≤ q) : Mod p →ₗ[R] Mod q :=
  (rel p).mapQ (rel q) (freeMap h) fun x hx ↦ by
    simpa [rel, incl_freeMap] using (le_def.mp h).2 hx

private instance : DirectedSystem (fun p : Stage f ↦ Mod p) (fun _ _ h ↦ trans h) where
  map_self _ x := by
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    simp [trans, freeMap]
  map_map _ _ _ _ _ x := by
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    simp [trans, freeMap, ← Finsupp.mapDomain_comp]
    -- The composite of the two inclusions of index sets is the inclusion, pointwise.
    rfl

/-- The map from `M` to a stage. -/
private noncomputable def ι (p : Stage f) : M →ₗ[R] Mod p := (rel p).mkQ ∘ₗ LinearMap.inl R M _

/-- The map from a stage to `N`. -/
private noncomputable def φ (p : Stage f) : Mod p →ₗ[R] N :=
  (rel p).liftQ (f.coprod (Finsupp.linearCombination R _root_.id) ∘ₗ incl p) <| by
    rw [LinearMap.ker_comp]
    exact Submodule.comap_mono p.le_ker

private theorem φ_comp_ι (p : Stage f) : φ p ∘ₗ ι p = f :=
  LinearMap.ext fun m ↦ by simp [φ, ι, incl]

private theorem trans_comp_ι {p q : Stage f} (h : p ≤ q) : trans h ∘ₗ ι p = ι q :=
  LinearMap.ext fun m ↦ by simp [trans, ι, freeMap]

private theorem φ_trans {p q : Stage f} (h : p ≤ q) (x : Mod p) : φ q (trans h x) = φ p x := by
  induction x using Submodule.Quotient.induction_on with | H y => ?_
  simp [trans, φ, incl_freeMap]

private theorem exists_φ_eq (x : N) : ∃ (p : Stage f) (a : Mod p), φ p a = x :=
  ⟨⟨{x}, ⊥, Submodule.fg_bot, bot_le, bot_le⟩,
    Submodule.Quotient.mk (0, Finsupp.single ⟨x, by simp⟩ 1), by simp [φ, incl]⟩

/-- Two elements of a stage with the same image in `N` become equal after adding their
difference to the relations. -/
private theorem exists_trans_eq (p : Stage f) (a b : Mod p) (hab : φ p a = φ p b) :
    ∃ q, ∃ h : p ≤ q, trans h a = trans h b := by
  classical
  induction a using Submodule.Quotient.induction_on with | H y₁ => ?_
  induction b using Submodule.Quotient.induction_on with | H y₂ => ?_
  have hd : incl p (y₁ - y₂) ∈ ker (f.coprod (Finsupp.linearCombination R _root_.id)) := by
    rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
    simpa [φ] using hab
  have hd' : incl p (y₁ - y₂) ∈ (⊤ : Submodule R M).prod (Finsupp.supported R R (p.s : Set N)) :=
    ⟨trivial, Finsupp.mapDomain_support.trans fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact y.property⟩
  let q : Stage f := ⟨p.s, p.K ⊔ Submodule.span R {incl p (y₁ - y₂)},
    p.fg.sup (Submodule.fg_span_singleton _),
    sup_le p.le_ker ((Submodule.span_singleton_le_iff_mem _ _).mpr hd),
    sup_le p.le_prod ((Submodule.span_singleton_le_iff_mem _ _).mpr hd')⟩
  have hpq : p ≤ q := le_def.mpr ⟨subset_rfl, le_sup_left⟩
  refine ⟨q, hpq, ?_⟩
  rw [trans, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq, rel,
    Submodule.mem_comap, ← map_sub, incl_freeMap]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- The map from `M` to each stage is pure, hence split, since its cokernel is finitely
presented. -/
private theorem exists_retraction (hf : f.IsPure) (p : Stage f) :
    ∃ r : Mod p →ₗ[R] M, r ∘ₗ ι p = LinearMap.id := by
  -- The cokernel: `Rˢ` modulo the image of the relations.
  let L := (rel p).map (LinearMap.snd R M (Free p))
  have : Module.FinitePresentation R (Free p ⧸ L) :=
    Module.finitePresentation_of_free_of_surjective L.mkQ L.mkQ_surjective
      (by rw [Submodule.ker_mkQ]; exact (rel_fg p).map _)
  let g : Mod p →ₗ[R] Free p ⧸ L :=
    (rel p).liftQ (L.mkQ ∘ₗ LinearMap.snd R M _) fun y hy ↦ by
      simpa [L] using Submodule.mem_map_of_mem (f := LinearMap.snd R M (Free p)) hy
  have hg : Function.Surjective g := by
    intro c
    induction c using Submodule.Quotient.induction_on with | H a => ?_
    exact ⟨Submodule.Quotient.mk (0, a), rfl⟩
  have hexact : Function.Exact (ι p) g := by
    intro y
    induction y using Submodule.Quotient.induction_on with | H y => ?_
    obtain ⟨m, a⟩ := y
    simp only [g, ι, L, Submodule.liftQ_apply, comp_apply, snd_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Set.mem_range, inl_apply, Submodule.mem_map]
    constructor
    · rintro ⟨⟨m', a'⟩, hk, rfl⟩
      refine ⟨m - m', (Submodule.Quotient.eq _).mpr ?_⟩
      simpa using (rel p).neg_mem hk
    · rintro ⟨m', hm'⟩
      refine ⟨(m - m', a), ?_, rfl⟩
      simpa using (rel p).neg_mem ((Submodule.Quotient.eq _).mp hm')
  exact (isPure_iff_exists_retraction hexact hg).mp
    (IsPure.of_comp (g := φ p) (by rw [φ_comp_ι]; exact hf))

end Stage

variable {f} in
/-- **Pure maps are the directed colimits of split injections.** A linear map
`f : M → N` is pure if and only if there are a directed system `(Gᵢ)`, compatible maps
`φᵢ : Gᵢ → N` exhibiting `N` as its colimit, and compatible split injections `uᵢ : M → Gᵢ` with
`φᵢ ∘ uᵢ = f`. -/
theorem isPure_iff_exists_split_colimit :
    f.IsPure ↔ ∃ (ι : Type (max u v w)) (_ : Preorder ι) (_ : IsDirectedOrder ι)
      (G : ι → Type (max u v w)) (_ : ∀ i, AddCommGroup (G i)) (_ : ∀ i, Module R (G i))
      (t : ∀ i j, i ≤ j → G i →ₗ[R] G j) (_ : DirectedSystem G (t · · ·))
      (u : ∀ i, M →ₗ[R] G i) (φ : ∀ i, G i →ₗ[R] N),
      (∀ i, ∃ r : G i →ₗ[R] M, r ∘ₗ u i = LinearMap.id) ∧
      (∀ i j (h : i ≤ j), t i j h ∘ₗ u i = u j) ∧ (∀ i, φ i ∘ₗ u i = f) ∧
      (∀ i j (h : i ≤ j) x, φ j (t i j h x) = φ i x) ∧ (∀ x : N, ∃ i a, φ i a = x) ∧
      ∀ i (a b : G i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b := by
  refine ⟨fun hf ↦ ⟨Stage f, inferInstance, inferInstance, fun p ↦ Stage.Mod p, inferInstance,
    inferInstance, fun _ _ h ↦ Stage.trans h, inferInstance, Stage.ι, Stage.φ,
    Stage.exists_retraction hf, fun _ _ ↦ Stage.trans_comp_ι, Stage.φ_comp_ι,
    fun _ _ ↦ Stage.φ_trans, Stage.exists_φ_eq, Stage.exists_trans_eq⟩, ?_⟩
  rintro ⟨ι, _, _, G, _, _, t, _, u, φ, hsplit, htu, hφu, hφt, hcover, hker⟩
  obtain ⟨i, -⟩ := hcover 0
  rw [← hφu i]
  exact isPure_comp_of_colimit (fun j ↦ (hsplit j).elim fun _ hr ↦ isPure_of_comp_eq_id hr)
    htu hφt hcover hker i

end SplitColimit

end LinearMap

namespace Module.DirectLimit

variable {R : Type u} [CommRing R] {ι : Type*} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
  {G G' : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)] [∀ i, AddCommGroup (G' i)]
  [∀ i, Module R (G' i)] {t : ∀ i j, i ≤ j → G i →ₗ[R] G j} {t' : ∀ i j, i ≤ j → G' i →ₗ[R] G' j}
  [DirectedSystem G' (t' · · ·)]

/-- **Purity is stable under directed colimits**: the map induced on directed colimits by a
compatible family of pure maps is pure. -/
theorem isPure_map {g : ∀ i, G i →ₗ[R] G' i} (hg : ∀ i j h, g j ∘ₗ t i j h = t' i j h ∘ₗ g i)
    (hpure : ∀ i, (g i).IsPure) : (map g hg).IsPure := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact LinearMap.isPure_of_subsingleton _
  refine LinearMap.isPure_iff.mpr fun P _ _ ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨i, x, rfl⟩ := exists_lTensor_of_eq P z
  have hmap : map g hg ∘ₗ of R ι G t i = of R ι G' t' i ∘ₗ g i :=
    LinearMap.ext fun _ ↦ map_apply_of g hg _
  rw [← LinearMap.lTensor_comp_apply, hmap, LinearMap.lTensor_comp_apply,
    ← map_zero ((of R ι G' t' i).lTensor P)] at hz
  obtain ⟨j, hij, hj⟩ := exists_lTensor_eq_of_lTensor_of_eq hz
  rw [map_zero, ← LinearMap.lTensor_comp_apply, ← hg, LinearMap.lTensor_comp_apply,
    ← map_zero ((g j).lTensor P)] at hj
  rw [← lTensor_of_lTensor_f P hij, (hpure j).lTensor_injective P hj, map_zero]

end Module.DirectLimit

namespace RingHom

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

/-- **Purity passes to directed unions of subalgebras.** If an `R`-algebra `S` is the directed
union of subalgebras each pure over `R`, then `S` is pure over `R`. -/
theorem isPure_algebraMap_of_directed {ι : Type*} [Nonempty ι] {A : ι → Subalgebra R S}
    (hdir : Directed (· ≤ ·) A) (htop : ⨆ i, A i = ⊤) (hA : ∀ i, (algebraMap R (A i)).IsPure) :
    (algebraMap R S).IsPure := by
  rw [isPure_algebraMap_iff]
  refine LinearMap.isPure_of_directed (N' := fun i ↦ Subalgebra.toSubmodule (A i))
    (hdir.mono_comp _ fun _ _ h ↦ h) (eq_top_iff.mpr fun x _ ↦ ?_)
    (fun i x ↦ (A i).algebraMap_mem x) fun i ↦ ?_
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp <| (Subalgebra.coe_iSup_of_directed hdir).subset <|
      (SetLike.ext_iff.mp htop x).mpr trivial
    exact Submodule.mem_iSup_of_mem i hi
  · have : (Algebra.linearMap R S).codRestrict _ (fun x ↦ (A i).algebraMap_mem x) =
        (A i).toSubmoduleEquiv.symm.toLinearMap ∘ₗ Algebra.linearMap R (A i) :=
      LinearMap.ext fun _ ↦ rfl
    rw [this]
    exact (A i).toSubmoduleEquiv.symm.isPure.comp (isPure_algebraMap_iff.mp (hA i))

/-- An `R`-algebra is pure over `R` as soon as each of its finitely generated subalgebras is: it
is their directed union. -/
theorem isPure_algebraMap_of_forall_fg
    (h : ∀ A : Subalgebra R S, A.FG → (algebraMap R A).IsPure) : (algebraMap R S).IsPure := by
  have : Nonempty {A : Subalgebra R S // A.FG} := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
  refine isPure_algebraMap_of_directed (A := fun A : {A : Subalgebra R S // A.FG} ↦ A.val)
    (fun A B ↦ ⟨⟨_, A.property.sup B.property⟩, le_sup_left, le_sup_right⟩)
    (eq_top_iff.mpr fun x _ ↦ ?_) fun A ↦ h A.val A.property
  exact le_iSup (fun A : {A : Subalgebra R S // A.FG} ↦ A.val)
    ⟨_, Subalgebra.fg_adjoin_finset {x}⟩ (Algebra.subset_adjoin (by simp))

end RingHom
