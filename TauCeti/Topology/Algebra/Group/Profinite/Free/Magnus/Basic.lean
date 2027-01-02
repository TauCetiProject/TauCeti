/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.TruncatedMagnus
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Algebra.Algebra.Subalgebra
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.Topology.InverseSystem

/-!
# The profinite Magnus algebra

The noncommutative power series ring on a possibly infinite alphabet is the inverse
limit of the truncated Magnus algebras on finite subalphabets. We index a level by a
pair of a finite set of letters and the largest degree retained. The transition maps
kill omitted letters and discard words above the new degree bound.

This is the pro-free algebra of V. Abrashkin, *Modified proof of a local analogue of
the Grothendieck conjecture*, §1.2. We use the compatible-family presentation of
`TauCeti.completedGroupAlgebra`. The construction makes sense over any commutative
ring. For profinite coefficients it is compact, Hausdorff and totally disconnected.

The coefficient model `TauCeti.WordSeries` uses concatenation convolution. Here
multiplication comes from the finite quotients, so maps into the limit can be
constructed from compatible algebra maps using `ProfiniteMagnusAlgebra.lift`.

The variables converge to zero and generate a dense subalgebra
(`ProfiniteMagnusAlgebra.dense_adjoin_range_ι`). For Hausdorff topological rings,
`ProfiniteMagnusAlgebra.closure_pow_filtration_one` identifies the closed powers
of the augmentation ideal with the filtration by word length. This distinguishes
the filtration used for infinite alphabets from purely algebraic ideal powers.
-/

public section

noncomputable section

namespace TauCeti

open Filter Topology

variable (R : Type*) [CommRing R] (I : Type*)

namespace TruncatedMagnusAlgebra

variable {R I} {d : ℕ} [TopologicalSpace R]

/-- The module topology on a truncated Magnus algebra. When `R` is a topological ring and
`I` is finite, this is the product topology on the coefficients of the word basis. -/
instance : TopologicalSpace (TruncatedMagnusAlgebra R I d) :=
  moduleTopology R _

instance : IsModuleTopology R (TruncatedMagnusAlgebra R I d) := ⟨rfl⟩

instance [IsTopologicalRing R] [Finite I] : IsTopologicalRing (TruncatedMagnusAlgebra R I d) :=
  IsModuleTopology.isTopologicalRing R _

instance [IsTopologicalRing R] [T2Space R] : T2Space (TruncatedMagnusAlgebra R I d) :=
  t2Space_moduleTopology (R := R)

instance [CompactSpace R] [Finite I] : CompactSpace (TruncatedMagnusAlgebra R I d) :=
  have := IsModuleTopology.toContinuousAdd R (TruncatedMagnusAlgebra R I d)
  Module.Finite.compactSpace R _

instance [IsTopologicalRing R] [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (TruncatedMagnusAlgebra R I d) :=
  ModuleTopology.totallyDisconnectedSpace (basisWords R I d)

end TruncatedMagnusAlgebra

namespace ProfiniteMagnusAlgebra

open TruncatedMagnusAlgebra

open Classical in
/-- The transition from a larger finite alphabet and degree bound to a smaller one. -/
def transition {k l : Finset I × ℕ} (h : k ≤ l) :
    TruncatedMagnusAlgebra R l.1 l.2 →ₐ[R] TruncatedMagnusAlgebra R k.1 k.2 :=
  (rename fun i : l.1 ↦ if hi : i.val ∈ k.1 then some ⟨i.val, hi⟩ else none).comp
    (truncate h.2)

variable {I}

open Classical in
/-- A transition truncates the degree and deletes the letters outside the smaller alphabet. -/
theorem transition_apply {k l : Finset I × ℕ} (h : k ≤ l)
    (x : TruncatedMagnusAlgebra R l.1 l.2) :
    transition R I h x =
      rename (fun i : l.1 ↦ if hi : i.val ∈ k.1 then some ⟨i.val, hi⟩ else none)
        (truncate h.2 x) :=
  (rfl)

open Classical in
@[simp]
theorem transition_ι {k l : Finset I × ℕ} (h : k ≤ l) (i : l.1) :
    transition R I h (ι R l.1 l.2 i) =
      if hi : i.val ∈ k.1 then ι R k.1 k.2 ⟨i.val, hi⟩ else 0 := by
  by_cases hi : i.val ∈ k.1 <;> simp [transition_apply, hi]

@[simp]
theorem transition_self {k : Finset I × ℕ} :
    transition R I (le_refl k) = AlgHom.id R _ :=
  algHom_ext fun i ↦ by simp

@[simp]
theorem transition_transition {k l m : Finset I × ℕ} (h : k ≤ l) (g : l ≤ m)
    (x : TruncatedMagnusAlgebra R m.1 m.2) :
    transition R I h (transition R I g x) = transition R I (h.trans g) x := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) x
  by_cases hi : i.val ∈ l.1
  · simp [hi]
  · have hk : i.val ∉ k.1 := fun hk ↦ hi (h.1 hk)
    simp [hi, hk]

variable (I)

/-- Compatible families in the product of the truncated algebras. -/
private def subalgebra :
    Subalgebra R (∀ k : Finset I × ℕ, TruncatedMagnusAlgebra R k.1 k.2) :=
  let ev := Pi.evalAlgHom R (fun k : Finset I × ℕ ↦ TruncatedMagnusAlgebra R k.1 k.2)
  (⨅ k, ⨅ l, ⨅ h : k ≤ l, AlgHom.equalizer ((transition R I h).comp (ev l)) (ev k)).copy
    {x | ∀ ⦃k l⦄ (h : k ≤ l), transition R I h (x l) = x k} (by
      ext x
      simp [ev])

end ProfiniteMagnusAlgebra

/-- The profinite Magnus algebra on `I` over `R`, with variables converging to zero.
Its projections to the truncated algebras on finite subsets determine an element uniquely.
Use `ProfiniteMagnusAlgebra.mk` to construct an element from its projections. -/
def ProfiniteMagnusAlgebra : Type _ := ProfiniteMagnusAlgebra.subalgebra R I

namespace ProfiniteMagnusAlgebra

@[no_expose] instance : Ring (ProfiniteMagnusAlgebra R I) :=
  inferInstanceAs (Ring (subalgebra R I))

@[no_expose] instance : Algebra R (ProfiniteMagnusAlgebra R I) :=
  inferInstanceAs (Algebra R (subalgebra R I))

/-- Projection onto a finite alphabet and a bounded range of degrees. -/
def proj (k : Finset I × ℕ) :
    ProfiniteMagnusAlgebra R I →ₐ[R] TruncatedMagnusAlgebra R k.1 k.2 :=
  (Pi.evalAlgHom R (fun l : Finset I × ℕ ↦ TruncatedMagnusAlgebra R l.1 l.2) k).comp
    (subalgebra R I).val

variable {R I}

/-- The projections commute with deletion and truncation. -/
@[simp]
theorem transition_proj {k l : Finset I × ℕ} (h : k ≤ l) (x : ProfiniteMagnusAlgebra R I) :
    transition R I h (proj R I l x) = proj R I k x :=
  x.property h

@[ext]
theorem ext {x y : ProfiniteMagnusAlgebra R I}
    (h : ∀ k, proj R I k x = proj R I k y) : x = y :=
  Subtype.ext (funext h)

/-- Construct a series from compatible truncations. -/
def mk (x : ∀ k : Finset I × ℕ, TruncatedMagnusAlgebra R k.1 k.2)
    (hx : ∀ ⦃k l⦄ (h : k ≤ l), transition R I h (x l) = x k) :
    ProfiniteMagnusAlgebra R I :=
  ⟨x, hx⟩

@[simp]
theorem proj_mk (x : ∀ k : Finset I × ℕ, TruncatedMagnusAlgebra R k.1 k.2)
    (hx : ∀ ⦃k l⦄ (h : k ≤ l), transition R I h (x l) = x k) (k : Finset I × ℕ) :
    proj R I k (mk x hx) = x k :=
  (rfl)

section Lift

variable {A : Type*} [Semiring A] [Algebra R A]
  (f : ∀ k : Finset I × ℕ, A →ₐ[R] TruncatedMagnusAlgebra R k.1 k.2)
  (hf : ∀ ⦃k l⦄ (h : k ≤ l) a, transition R I h (f l a) = f k a)

/-- The unique algebra homomorphism with a given compatible family of projections. -/
def lift : A →ₐ[R] ProfiniteMagnusAlgebra R I :=
  (AlgHom.pi f).codRestrict (subalgebra R I) fun a _ _ h ↦ hf h a

@[simp]
theorem proj_lift (k : Finset I × ℕ) (a : A) :
    proj R I k (lift f hf a) = f k a :=
  (rfl)

/-- Composing the lift with a projection recovers the corresponding algebra map. -/
@[simp]
theorem proj_comp_lift (k : Finset I × ℕ) : (proj R I k).comp (lift f hf) = f k :=
  AlgHom.ext (proj_lift f hf k)

/-- Algebra maps into the limit are determined by their composites with all projections. -/
theorem algHom_ext {g₁ g₂ : A →ₐ[R] ProfiniteMagnusAlgebra R I}
    (h : ∀ k, (proj R I k).comp g₁ = (proj R I k).comp g₂) : g₁ = g₂ :=
  AlgHom.ext fun a ↦ ext fun k ↦ AlgHom.congr_fun (h k) a

end Lift

variable (R I)

open Classical in
/-- The variable indexed by `i`. -/
def ι (i : I) : ProfiniteMagnusAlgebra R I :=
  mk (fun k ↦ if hi : i ∈ k.1 then TruncatedMagnusAlgebra.ι R k.1 k.2 ⟨i, hi⟩ else 0)
    fun k l h ↦ by
      by_cases hi : i ∈ l.1
      · simp [hi]
      · have hk : i ∉ k.1 := fun hk ↦ hi (h.1 hk)
        simp [hi, hk]

variable {R I}

open Classical in
theorem proj_ι (k : Finset I × ℕ) (i : I) :
    proj R I k (ι R I i) =
      if hi : i ∈ k.1 then TruncatedMagnusAlgebra.ι R k.1 k.2 ⟨i, hi⟩ else 0 :=
  (rfl)

@[simp]
theorem proj_ι_of_mem {k : Finset I × ℕ} {i : I} (hi : i ∈ k.1) :
    proj R I k (ι R I i) = TruncatedMagnusAlgebra.ι R k.1 k.2 ⟨i, hi⟩ := by
  rw [proj_ι, dite_eq_left hi]

@[simp]
theorem proj_ι_of_notMem {k : Finset I × ℕ} {i : I} (hi : i ∉ k.1) :
    proj R I k (ι R I i) = 0 := by
  rw [proj_ι, dite_eq_right hi]

/-- Evaluating a polynomial in the variables of one level lifts it to the limit. -/
@[simp]
theorem proj_lift_ι (k : Finset I × ℕ) (x : FreeAlgebra R k.1) :
    proj R I k (FreeAlgebra.lift R (fun i : k.1 ↦ ι R I i.val) x) =
      TruncatedMagnusAlgebra.mk R k.1 k.2 x := by
  rw [← AlgHom.comp_apply]
  exact AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun i ↦ by simp)) x

/-- Every finite truncation lifts to a series. -/
theorem proj_surjective (k : Finset I × ℕ) : Function.Surjective (proj R I k) := by
  intro y
  obtain ⟨x, rfl⟩ := TruncatedMagnusAlgebra.mk_surjective y
  exact ⟨_, proj_lift_ι k x⟩

section Topology

variable [TopologicalSpace R]

/-- The inverse-limit topology is induced by the projections to finite free modules
with their module topologies. -/
@[no_expose] instance : TopologicalSpace (ProfiniteMagnusAlgebra R I) :=
  inferInstanceAs (TopologicalSpace (subalgebra R I))

/-- The finite projections jointly induce the inverse-limit topology. -/
theorem isInducing_proj :
    IsInducing fun (x : ProfiniteMagnusAlgebra R I) k ↦ proj R I k x :=
  ⟨rfl⟩

/-- The projections embed the Magnus algebra into the product of its finite levels. -/
theorem isEmbedding_proj :
    IsEmbedding fun (x : ProfiniteMagnusAlgebra R I) k ↦ proj R I k x :=
  ⟨isInducing_proj, fun _ _ h ↦ ext (congrFun h)⟩

/-- Convergence is tested on all finite truncations. -/
theorem tendsto_iff {X : Type*} {f : X → ProfiniteMagnusAlgebra R I} {u : Filter X}
    {x : ProfiniteMagnusAlgebra R I} :
    Tendsto f u (𝓝 x) ↔ ∀ k, Tendsto (fun a ↦ proj R I k (f a)) u (𝓝 (proj R I k x)) :=
  isInducing_proj.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- Continuity into the inverse limit is equivalent to continuity of each projection. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ProfiniteMagnusAlgebra R I} :
    Continuous f ↔ ∀ k, Continuous (fun a ↦ proj R I k (f a)) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff]
  exact forall_comm

@[fun_prop]
theorem continuous_proj (k : Finset I × ℕ) : Continuous (proj R I k) :=
  continuous_iff.mp continuous_id k

/-- The variables converge to zero along the cofinite filter, since each projection
annihilates all but finitely many of them. -/
theorem tendsto_ι : Tendsto (ι R I) cofinite (𝓝 0) := by
  refine tendsto_iff.mpr fun k ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [k.1.finite_toSet.compl_mem_cofinite] with i hi
  rw [map_zero, proj_ι_of_notMem hi]

/-- It suffices to approximate a series exactly at each individual level to put it
in the closure. The approximant may depend on the level. -/
theorem mem_closure_of_forall_exists_proj_eq {s : Set (ProfiniteMagnusAlgebra R I)}
    {x : ProfiniteMagnusAlgebra R I} (h : ∀ k, ∃ y ∈ s, proj R I k y = proj R I k x) :
    x ∈ closure s := by
  classical
  refine IsInducing.mem_closure_of_forall_exists_proj_eq
    (p := fun k ↦ ⇑(proj R I k)) isInducing_proj ?_ h
  intro k l hkl y hy
  rw [← transition_proj hkl y, hy, transition_proj]

variable (R I)

/-- The noncommutative polynomials are dense. Thus `ContinuousAlgHom.ext_on` reduces
equality of continuous algebra maps into Hausdorff algebras to equality on the variables. -/
theorem dense_adjoin_range_ι :
    Dense (Algebra.adjoin R (Set.range (ι R I)) : Set (ProfiniteMagnusAlgebra R I)) := by
  intro x
  refine mem_closure_of_forall_exists_proj_eq fun k ↦ ?_
  obtain ⟨a, ha⟩ := TruncatedMagnusAlgebra.mk_surjective (proj R I k x)
  refine ⟨_, ?_, (proj_lift_ι k a).trans ha⟩
  have h : Set.range (fun i : k.1 ↦ ι R I i.val) ⊆ Set.range (ι R I) :=
    fun _ ⟨i, hi⟩ ↦ ⟨i.val, hi⟩
  apply Algebra.adjoin_mono h
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  exact ⟨a, rfl⟩

instance : ContinuousSMul R (ProfiniteMagnusAlgebra R I) :=
  inferInstanceAs (ContinuousSMul R (subalgebra R I))

variable [IsTopologicalRing R]

instance : IsTopologicalRing (ProfiniteMagnusAlgebra R I) :=
  inferInstanceAs (IsTopologicalRing (subalgebra R I))

instance [T2Space R] : T2Space (ProfiniteMagnusAlgebra R I) :=
  inferInstanceAs (T2Space (subalgebra R I))

instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (ProfiniteMagnusAlgebra R I) :=
  inferInstanceAs (TotallyDisconnectedSpace (subalgebra R I))

/-- Over a compact Hausdorff ring the Magnus algebra is compact. -/
instance [T2Space R] [CompactSpace R] : CompactSpace (ProfiniteMagnusAlgebra R I) := by
  have hc : IsClosed {x : ∀ k : Finset I × ℕ, TruncatedMagnusAlgebra R k.1 k.2 |
      ∀ ⦃k l⦄ (h : k ≤ l), transition R I h (x l) = x k} :=
    isClosed_setOf_forall_map_eq fun _ _ h ↦
      IsModuleTopology.continuous_of_linearMap (transition R I h).toLinearMap
  exact isCompact_iff_compactSpace.mp hc.isCompact

end Topology

section Filtration

variable (R I)

/-- The augmentation, or constant coefficient, taken at the empty alphabet in degree zero. -/
def augmentation : ProfiniteMagnusAlgebra R I →ₐ[R] R :=
  (TruncatedMagnusAlgebra.augmentation R (∅ : Finset I) 0).comp (proj R I (∅, 0))

variable {R I}

/-- The constant term can be read at any level. -/
@[simp]
theorem augmentation_proj (k : Finset I × ℕ) (x : ProfiniteMagnusAlgebra R I) :
    TruncatedMagnusAlgebra.augmentation R k.1 k.2 (proj R I k x) = augmentation R I x := by
  have hk : (∅, 0) ≤ k := ⟨Finset.empty_subset _, Nat.zero_le _⟩
  rw [augmentation, AlgHom.comp_apply, ← transition_proj hk x, transition_apply,
    TruncatedMagnusAlgebra.augmentation_rename, TruncatedMagnusAlgebra.augmentation_truncate]

@[simp]
theorem augmentation_ι (i : I) : augmentation R I (ι R I i) = 0 := by
  rw [augmentation, AlgHom.comp_apply, proj_ι_of_notMem (by simp), map_zero]

@[fun_prop]
theorem continuous_augmentation [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (augmentation R I) :=
  (IsModuleTopology.continuous_of_linearMap
    (TruncatedMagnusAlgebra.augmentation R (∅ : Finset I) 0).toLinearMap).comp
      (continuous_proj (∅, 0))

/-- The word-length filtration. Its first step is the augmentation ideal. Over a Hausdorff
topological ring, each step is the closure of the corresponding power of that ideal. -/
def filtration (q : ℕ) : Ideal (ProfiniteMagnusAlgebra R I) :=
  ⨅ k, (TruncatedMagnusAlgebra.filtration q).comap (proj R I k).toRingHom

/-- A series lies in filtration `q` iff all of its projections do. -/
theorem mem_filtration_iff {q : ℕ} {x : ProfiniteMagnusAlgebra R I} :
    x ∈ filtration q ↔ ∀ k, proj R I k x ∈ TruncatedMagnusAlgebra.filtration q :=
  Ideal.mem_iInf

@[simp]
theorem filtration_zero : filtration (R := R) (I := I) 0 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_filtration_iff.mpr fun k ↦ by simp

theorem filtration_antitone : Antitone (filtration (R := R) (I := I)) :=
  fun _ _ h _ hx ↦ mem_filtration_iff.mpr fun k ↦
    TruncatedMagnusAlgebra.filtration_antitone h (mem_filtration_iff.mp hx k)

/-- The word-length filtration is multiplicative. -/
theorem mul_mem_filtration {m n : ℕ} {x y : ProfiniteMagnusAlgebra R I}
    (hx : x ∈ filtration m) (hy : y ∈ filtration n) : x * y ∈ filtration (m + n) := by
  refine mem_filtration_iff.mpr fun k ↦ ?_
  rw [map_mul]
  exact TruncatedMagnusAlgebra.mul_mem_filtration (mem_filtration_iff.mp hx k)
    (mem_filtration_iff.mp hy k)

instance (q : ℕ) : (filtration (R := R) (I := I) q).IsTwoSided := by
  unfold filtration
  infer_instance

/-- Projecting and then cutting down the degree is the projection at the lower degree. -/
@[simp]
theorem truncate_proj (s : Finset I) {e d : ℕ} (h : e ≤ d) (x : ProfiniteMagnusAlgebra R I) :
    TruncatedMagnusAlgebra.truncate h (proj R I (s, d) x) = proj R I (s, e) x := by
  have hle : (s, e) ≤ (s, d) := ⟨le_rfl, h⟩
  have ht : transition R I hle = TruncatedMagnusAlgebra.truncate h :=
    TruncatedMagnusAlgebra.algHom_ext fun i ↦ by
      rw [transition_ι, dite_eq_left i.property, TruncatedMagnusAlgebra.truncate_ι]
  rw [← ht, transition_proj]

/-- Vanishing through degree `q` is tested just at degree bound `q`, on each alphabet. -/
theorem mem_filtration_succ_iff {q : ℕ} {x : ProfiniteMagnusAlgebra R I} :
    x ∈ filtration (q + 1) ↔ ∀ s, proj R I (s, q) x = 0 := by
  rw [mem_filtration_iff]
  refine ⟨fun h s ↦ ?_, fun h ⟨s, d⟩ ↦ ?_⟩
  · simpa [TruncatedMagnusAlgebra.filtration_eq_bot (Nat.lt_succ_self q)] using h (s, q)
  · rcases le_total q d with hqd | hdq
    · rw [← TruncatedMagnusAlgebra.ker_truncate hqd, RingHom.mem_ker]
      exact (truncate_proj s hqd x).trans (h s)
    · rw [← truncate_proj s hdq, h, map_zero]
      exact zero_mem _

/-- The word-length filtration separates series. -/
@[simp]
theorem iInf_filtration : ⨅ q, filtration (R := R) (I := I) q = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ext fun ⟨s, d⟩ ↦ ?_
  rw [map_zero]
  exact mem_filtration_succ_iff.mp (Ideal.mem_iInf.mp hx (d + 1)) s

/-- Each projection detects the augmentation ideal. -/
@[simp]
theorem comap_proj_filtration_one (k : Finset I × ℕ) :
    (TruncatedMagnusAlgebra.filtration 1).comap
      (proj R I k : ProfiniteMagnusAlgebra R I →+* TruncatedMagnusAlgebra R k.1 k.2) =
      RingHom.ker (augmentation R I : ProfiniteMagnusAlgebra R I →+* R) := by
  ext x
  simp [Ideal.mem_comap, ← TruncatedMagnusAlgebra.augmentation_eq_zero_iff, RingHom.mem_ker]

/-- The augmentation ideal consists of the series of positive filtration. -/
@[simp]
theorem ker_augmentation :
    RingHom.ker (augmentation R I : ProfiniteMagnusAlgebra R I →+* R) = filtration 1 := by
  simp only [filtration, AlgHom.toRingHom_eq_coe, comap_proj_filtration_one, iInf_const]

theorem ι_mem_filtration_one (i : I) : ι R I i ∈ filtration 1 := by
  rw [← ker_augmentation, RingHom.mem_ker]
  exact augmentation_ι i

/-- Powers of the augmentation ideal are contained in the word-length filtration. -/
theorem pow_filtration_one_le (q : ℕ) :
    filtration (R := R) (I := I) 1 ^ q ≤ filtration q := by
  refine fun x hx ↦ mem_filtration_iff.mpr fun k ↦ ?_
  rw [TruncatedMagnusAlgebra.filtration_eq_pow]
  exact Ideal.map_mem_pow_of_le_comap (proj R I k).toRingHom (by simp) hx

/-- At each finite level the actual powers of the augmentation ideal already give
the entire truncated word-length filtration. -/
theorem map_proj_pow_filtration_one (k : Finset I × ℕ) (q : ℕ) :
    (filtration 1 ^ q).map
      (proj R I k : ProfiniteMagnusAlgebra R I →+* TruncatedMagnusAlgebra R k.1 k.2) =
      TruncatedMagnusAlgebra.filtration q := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦
    mem_filtration_iff.mp (pow_filtration_one_le q hx) k) ?_
  have hs : Function.Surjective (proj R I k).toRingHom := proj_surjective k
  have hm : (filtration 1).map (proj R I k).toRingHom = TruncatedMagnusAlgebra.filtration 1 := by
    rw [← ker_augmentation, ← comap_proj_filtration_one k]
    exact Ideal.map_comap_of_surjective _ hs _
  rw [TruncatedMagnusAlgebra.filtration_eq_pow, ← hm]
  exact Ideal.pow_map_le_map_pow_of_surjective hs _ q

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- Each step of the word-length filtration is closed. -/
theorem isClosed_filtration (q : ℕ) :
    IsClosed {x : ProfiniteMagnusAlgebra R I | x ∈ filtration q} := by
  cases q with
  | zero => simp
  | succ q =>
    have he : {x : ProfiniteMagnusAlgebra R I | x ∈ filtration (q + 1)} =
        ⋂ s, {x | proj R I (s, q) x = 0} := by
      ext
      simp [mem_filtration_succ_iff]
    rw [he]
    exact isClosed_iInter fun s ↦ isClosed_eq (continuous_proj _) continuous_const

/-- The word-length filtration gives precisely the closed powers of the augmentation ideal,
even for infinitely many variables. -/
theorem closure_pow_filtration_one (q : ℕ) :
    closure {x : ProfiniteMagnusAlgebra R I | x ∈ filtration 1 ^ q} = {x | x ∈ filtration q} := by
  refine Set.Subset.antisymm (closure_minimal (pow_filtration_one_le q) (isClosed_filtration q))
    fun x hx ↦ mem_closure_of_forall_exists_proj_eq fun k ↦ ?_
  have hk := mem_filtration_iff.mp hx k
  rw [← map_proj_pow_filtration_one k] at hk
  exact (Ideal.mem_map_iff_of_surjective _ (proj_surjective k)).mp hk

end Filtration

end ProfiniteMagnusAlgebra
end TauCeti
