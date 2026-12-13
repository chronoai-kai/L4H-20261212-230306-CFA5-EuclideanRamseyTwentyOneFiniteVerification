import TableIntervals

def accepted9 : List (ℕ × ℤ) :=
  [(1,4655851200),
  (44,4655851200)]

def rejected9_0 : List (ℕ × ℤ) :=
  [(0,0),
  (2,5587021440),
  (3,698377680),
  (4,10750783680),
  (5,1163962800),
  (6,0),
  (7,9311702400),
  (8,14221509120),
  (9,2095133040),
  (10,0),
  (11,11639628000),
  (12,0),
  (13,5354228880),
  (14,8147739600),
  (15,3491888400),
  (16,6285399120),
  (17,15131516400),
  (18,0),
  (19,14433138720),
  (20,0)]

def rejected9_1 : List (ℕ × ℤ) :=
  [(21,698377680),
  (22,12803590800),
  (23,18623404800),
  (24,0),
  (25,1163962800),
  (26,13269175920),
  (27,2095133040),
  (28,16295479200),
  (29,4190266080),
  (30,0),
  (31,2327925600),
  (32,5121436320),
  (33,698377680),
  (34,19787367600),
  (35,1163962800),
  (36,0),
  (37,15385471920),
  (38,1163962800),
  (39,698377680),
  (40,0)]

def rejected9_2 : List (ℕ × ℤ) :=
  [(41,16570597680),
  (42,0),
  (43,232792560)]

def rejected9 : List (ℕ × ℤ) := rejected9_0 ++ rejected9_1 ++ rejected9_2

theorem checked_keys_9 : (accepted9.map Prod.fst).toFinset ∪
    (rejected9.map Prod.fst).toFinset = Finset.range (5*9) := by
  decide +kernel

theorem period_card_9 : (tablePeriodIntervals 9 accepted9).card = 2 := by
  decide +kernel

theorem admissible_9 : ∀ entry ∈ accepted9, tableEntryAdmissible 9 entry := by
  intro entry member
  simp only [accepted9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 9 rejected9_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 9 rejected9_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 9 rejected9_2 = true := by
  decide +kernel

theorem checked_rejections_9 : ∀ entry ∈ rejected9,
    (((9-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((9 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 9 (by decide)
  simp only [rejected9, rejectionChecks_append,
    show (rejectionChecks 9 rejected9_0) = true from rejection_0, show (rejectionChecks 9 rejected9_1) = true from rejection_1, show (rejectionChecks 9 rejected9_2) = true from rejection_2, Bool.and_true]
