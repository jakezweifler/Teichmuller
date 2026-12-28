module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Local affine charts and analytic continuity

Given a family of complex points of an affine scheme, continuity of the
coordinate functions implies continuity of the map to the Zariski spectrum.
For a stack, one may lift on open neighbourhoods to different affine charts.
No agreement of lifts on overlaps is required beyond equality in the target.
-/

@[expose] public noncomputable section

namespace Teichmuller

universe u v

variable {A : Type} [CommRing A] [Algebra ℂ A]
    {T : Type u} [TopologicalSpace T] {S : Type v} [TopologicalSpace S]

/-- The image of the closed point of `Spec ℂ` under a complex point of `Spec A`. -/
def point (e : A →ₐ[ℂ] ℂ) : PrimeSpectrum A :=
  PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint ℂ)

@[simp] theorem point_mem_basicOpen (e : A →ₐ[ℂ] ℂ) (r : A) :
    point e ∈ PrimeSpectrum.basicOpen r ↔ e r ≠ 0 := by
  change e r ∉ IsLocalRing.maximalIdeal ℂ ↔ e r ≠ 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- Inverse images of principal opens are the nonvanishing loci of continuous functions. -/
theorem continuous_point (e : T → A →ₐ[ℂ] ℂ) (he : ∀ r, Continuous (fun t => e t r)) :
    Continuous (fun t => point (e t)) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨r, rfl⟩
  have hh : (fun t => point (e t)) ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) =
      {t | e t r ≠ 0} := Set.ext fun t => point_mem_basicOpen (e t) r
  rw [hh]
  exact isOpen_ne_fun (he r) continuous_const

/-- Continuity only has to be checked on generators of the coordinate algebra. -/
theorem continuous_eval_of_generators (e : T → A →ₐ[ℂ] ℂ) {G : Set A}
    (hG : Algebra.adjoin ℂ G = ⊤) (he : ∀ r ∈ G, Continuous (fun t => e t r))
    (r : A) : Continuous (fun t => e t r) := by
  have hr : r ∈ Algebra.adjoin ℂ G := by rw [hG]; exact Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact he x hx
  | algebraMap c => simp only [AlgHom.commutes]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => simp only [map_mul]; exact hx.mul hy

/-- A lift of a classifying map through an affine chart over `U`.
The chart `q` has its Zariski topology. The coordinates of `e` take values
in the ordinary complex plane. -/
structure AffineLift (a : T → S) (U : Set T) where
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra ℂ A]
  q : PrimeSpectrum A → S
  continuous_q : Continuous q
  e : U → A →ₐ[ℂ] ℂ
  eval : ∀ r, Continuous (fun t => e t r)
  fac : ∀ t : U, q (point (e t)) = a t

attribute [instance] AffineLift.commRing AffineLift.algebra

/-- A local lift gives continuity of the classifying map on its domain. -/
theorem AffineLift.continuousOn {a : T → S} {U : Set T} (L : AffineLift a U) :
    ContinuousOn a U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (fun t : U => L.q (point (L.e t))) = U.domRestrict a := funext L.fac
  rw [← h]
  exact L.continuous_q.comp (continuous_point L.e L.eval)

/-- Local analytic lifts through affine charts imply Zariski continuity. -/
theorem continuous_of_affineLifts (a : T → S)
    (h : ∀ t, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ Nonempty (AffineLift a U)) :
    Continuous a := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨U, hU, ht, ⟨L⟩⟩ := h t
  exact L.continuousOn.continuousAt (hU.mem_nhds ht)

/-- An indexed open cover can equally well be used. -/
theorem continuous_of_affineCover (a : T → S) {ι : Type*} (U : ι → Set T)
    (hU : ∀ i, IsOpen (U i)) (cover : ∀ t, ∃ i, t ∈ U i)
    (lifts : ∀ i, AffineLift a (U i)) : Continuous a := by
  refine continuous_of_affineLifts a fun t => ?_
  obtain ⟨i, hi⟩ := cover t
  exact ⟨U i, hU i, hi, ⟨lifts i⟩⟩

end Teichmuller

end
