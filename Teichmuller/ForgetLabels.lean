module

public import Teichmuller.AddLabels

/-!
# Connectedness from the unpointed case

Forgetting ordered marks on isomorphism classes can have stabilizers.
Each fibre is nevertheless covered by the configuration space of one
fixed representative of the underlying unmarked curve. This argument
requires no choice of a continuous family of representatives.
-/

@[expose] public noncomputable section
namespace Teichmuller.Algebraization
universe u v
variable {C : Type u} {g n : ℕ} (A : Algebraization g 0 C)

/-- Forgetting labels respects equivalence, including automorphisms. -/
theorem same_base {p q : A.Tuples n} (h : (A.tupleSetoid n).r p q) : p.1 = q.1 := by
  obtain ⟨f, hf, hi, _⟩ := (show (A.tupleCurve p).Bihol (A.tupleCurve q) from h)
  exact A.reflect _ _ ⟨f, hf, hi, fun i => Fin.elim0 i⟩

def forgetLabels (n : ℕ) : A.PointedClasses n → C :=
  Quotient.lift (fun p : A.Tuples n => p.1) (fun _ _ h => A.same_base h)

def addLabels (n : ℕ) (c : C) (x : Configuration (A.analytify c).space n) :
    A.PointedClasses n := Quotient.mk _ ⟨c, x⟩

@[simp] theorem forgetLabels_addLabels (c : C) (x : Configuration (A.analytify c).space n) :
    A.forgetLabels n (A.addLabels n c x) = c := rfl

/-- All representatives over c come from the *same* surface. -/
theorem range_addLabels (n : ℕ) (c : C) :
    Set.range (A.addLabels n c) = A.forgetLabels n ⁻¹' {c} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact A.forgetLabels_addLabels c x
  · obtain ⟨⟨d, x⟩, rfl⟩ := Quotient.mk_surjective y
    intro he
    change d = c at he
    subst d
    exact ⟨x, rfl⟩

/-- No pointed segment families are needed if the forgetful map is open
and continuous in the topologies being used. -/
theorem pointed_connected (n : ℕ) [TopologicalSpace C] [ConnectedSpace C]
    [TopologicalSpace (A.PointedClasses n)]
    (hf : Continuous (A.forgetLabels n)) (ho : IsOpenMap (A.forgetLabels n))
    (ha : ∀ c, Continuous (A.addLabels n c)) : ConnectedSpace (A.PointedClasses n) :=
  pointed_connected_of_forget n (A.forgetLabels n) hf ho (fun c => (A.analytify c).space)
    (A.addLabels n) ha (A.range_addLabels n)

/-- Dense complex points then give the whole pointed Zariski space. -/
theorem connected_of_forgetLabels {Y : Type v} [TopologicalSpace Y]
    (n : ℕ) [TopologicalSpace C] [ConnectedSpace C]
    [TopologicalSpace (A.PointedClasses n)]
    (hf : Continuous (A.forgetLabels n)) (ho : IsOpenMap (A.forgetLabels n))
    (ha : ∀ c, Continuous (A.addLabels n c)) (j : A.PointedClasses n → Y)
    (hc : Continuous j) (hd : DenseRange j) : ConnectedSpace Y := by
  let := A.pointed_connected n hf ho ha
  exact { toPreconnectedSpace := hd.preconnectedSpace hc
          toNonempty := Nonempty.map j inferInstance }

end Teichmuller.Algebraization
end
