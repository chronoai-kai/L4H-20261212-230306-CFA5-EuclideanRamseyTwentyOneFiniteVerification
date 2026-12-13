import TableIntervals

def accepted12 : List (ℕ × ℤ) :=
  []

def rejected12_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,7449361920),
  (2,931170240),
  (3,0),
  (4,931170240),
  (5,0),
  (6,0),
  (7,232792560),
  (8,0),
  (9,7359826320),
  (10,0),
  (11,12168702000),
  (12,2793510720),
  (13,1396755360),
  (14,10285198560),
  (15,0),
  (16,0),
  (17,465585120),
  (18,1396755360),
  (19,1396755360)]

def rejected12_1 : List (ℕ × ℤ) :=
  [(20,4655851200),
  (21,1841177520),
  (22,19173641760),
  (23,1396755360),
  (24,0),
  (25,0),
  (26,4655851200),
  (27,10010080080),
  (28,931170240),
  (29,3724680960),
  (30,0),
  (31,8380532160),
  (32,0),
  (33,3957473520),
  (34,9311702400),
  (35,0),
  (36,2793510720),
  (37,6052606560),
  (38,14517790560),
  (39,6031443600)]

def rejected12_2 : List (ℕ × ℤ) :=
  [(40,0),
  (41,931170240),
  (42,1396755360),
  (43,1396755360),
  (44,931170240),
  (45,0),
  (46,3682355040),
  (47,12570798240),
  (48,0),
  (49,1798851600),
  (50,0),
  (51,6607727280),
  (52,931170240),
  (53,698377680),
  (54,0),
  (55,0),
  (56,0),
  (57,0),
  (58,5587021440),
  (59,2793510720)]

def rejected12 : List (ℕ × ℤ) := rejected12_0 ++ rejected12_1 ++ rejected12_2

theorem checked_keys_12 : (accepted12.map Prod.fst).toFinset ∪
    (rejected12.map Prod.fst).toFinset = Finset.range (5*12) := by
  decide +kernel

theorem period_card_12 : (tablePeriodIntervals 12 accepted12).card = 0 := by
  decide +kernel

theorem admissible_12 : ∀ entry ∈ accepted12, tableEntryAdmissible 12 entry := by
  simp [accepted12]

private theorem rejection_0 : rejectionChecks 12 rejected12_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 12 rejected12_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 12 rejected12_2 = true := by
  decide +kernel

theorem checked_rejections_12 : ∀ entry ∈ rejected12,
    (((12-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((12 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 12 (by decide)
  simp only [rejected12, rejectionChecks_append,
    show (rejectionChecks 12 rejected12_0) = true from rejection_0, show (rejectionChecks 12 rejected12_1) = true from rejection_1, show (rejectionChecks 12 rejected12_2) = true from rejection_2, Bool.and_true]
