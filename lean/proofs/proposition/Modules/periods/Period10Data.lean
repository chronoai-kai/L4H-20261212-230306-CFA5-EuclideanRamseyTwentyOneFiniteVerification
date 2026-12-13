import TableIntervals

def accepted10 : List (ℕ × ℤ) :=
  []

def rejected10_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,5587021440),
  (2,2327925600),
  (3,9311702400),
  (4,4655851200),
  (5,0),
  (6,15829894080),
  (7,2327925600),
  (8,1396755360),
  (9,15258494160),
  (10,2327925600),
  (11,465585120),
  (12,1130706720),
  (13,9311702400),
  (14,4655851200),
  (15,1163962800),
  (16,6983776800),
  (17,2327925600),
  (18,931170240),
  (19,16295479200)]

def rejected10_1 : List (ℕ × ℤ) :=
  [(20,0),
  (21,6983776800),
  (22,931170240),
  (23,376049520),
  (24,4190266080),
  (25,0),
  (26,6518191680),
  (27,555120720),
  (28,465585120),
  (29,4655851200),
  (30,2327925600),
  (31,18623404800),
  (32,2327925600),
  (33,1396755360),
  (34,4655851200),
  (35,1163962800),
  (36,465585120),
  (37,2327925600),
  (38,1596291840),
  (39,3259095840)]

def rejected10_2 : List (ℕ × ℤ) :=
  [(40,0),
  (41,17586419760),
  (42,1862340480),
  (43,2793510720),
  (44,13501968480),
  (45,0),
  (46,6983776800),
  (47,2327925600),
  (48,9311702400),
  (49,3259095840)]

def rejected10 : List (ℕ × ℤ) := rejected10_0 ++ rejected10_1 ++ rejected10_2

theorem checked_keys_10 : (accepted10.map Prod.fst).toFinset ∪
    (rejected10.map Prod.fst).toFinset = Finset.range (5*10) := by
  decide +kernel

theorem period_card_10 : (tablePeriodIntervals 10 accepted10).card = 0 := by
  decide +kernel

theorem admissible_10 : ∀ entry ∈ accepted10, tableEntryAdmissible 10 entry := by
  simp [accepted10]

private theorem rejection_0 : rejectionChecks 10 rejected10_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 10 rejected10_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 10 rejected10_2 = true := by
  decide +kernel

theorem checked_rejections_10 : ∀ entry ∈ rejected10,
    (((10-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((10 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 10 (by decide)
  simp only [rejected10, rejectionChecks_append,
    show (rejectionChecks 10 rejected10_0) = true from rejection_0, show (rejectionChecks 10 rejected10_1) = true from rejection_1, show (rejectionChecks 10 rejected10_2) = true from rejection_2, Bool.and_true]
