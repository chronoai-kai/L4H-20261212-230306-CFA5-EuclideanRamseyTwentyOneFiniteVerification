import TableIntervals

def accepted13 : List (ℕ × ℤ) :=
  [(1,6983776800),
  (5,6983776800),
  (21,6518191680),
  (44,6518191680),
  (60,6983776800),
  (64,6983776800)]

def rejected13_0 : List (ℕ × ℤ) :=
  [(0,0),
  (2,5819814000),
  (3,11406835440),
  (4,11639628000),
  (6,12020561280),
  (7,2560718160),
  (8,19554575040),
  (9,3491888400),
  (10,0),
  (11,24443218800),
  (12,4655851200),
  (13,3026303280),
  (14,1862340480),
  (15,18124563600),
  (16,8846117280),
  (17,11639628000),
  (18,3301421760),
  (19,10630860240),
  (20,12803590800),
  (22,3491888400)]

def rejected13_1 : List (ℕ × ℤ) :=
  [(23,9544494960),
  (24,1920538620),
  (25,1163962800),
  (26,0),
  (27,310390080),
  (28,1629547920),
  (29,2793510720),
  (30,0),
  (31,1163962800),
  (32,17459442000),
  (33,27935107200),
  (34,931170240),
  (35,1163962800),
  (36,2095133040),
  (37,465585120),
  (38,12182810640),
  (39,3026303280),
  (40,0),
  (41,13210977780),
  (42,5587021440)]

def rejected13_2 : List (ℕ × ℤ) :=
  [(43,1396755360),
  (45,2327925600),
  (46,4500656160),
  (47,4465384560),
  (48,3491888400),
  (49,6285399120),
  (50,21616452000),
  (51,13269175920),
  (52,0),
  (53,4888643760),
  (54,20951330400),
  (55,1163962800),
  (56,11639628000),
  (57,18390612240),
  (58,2327925600),
  (59,3110955120),
  (61,3491888400),
  (62,931170240),
  (63,9311702400)]

def rejected13 : List (ℕ × ℤ) := rejected13_0 ++ rejected13_1 ++ rejected13_2

theorem checked_keys_13 : (accepted13.map Prod.fst).toFinset ∪
    (rejected13.map Prod.fst).toFinset = Finset.range (5*13) := by
  decide +kernel

theorem period_card_13 : (tablePeriodIntervals 13 accepted13).card = 6 := by
  decide +kernel

theorem admissible_13 : ∀ entry ∈ accepted13, tableEntryAdmissible 13 entry := by
  intro entry member
  simp only [accepted13, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 13 rejected13_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 13 rejected13_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 13 rejected13_2 = true := by
  decide +kernel

theorem checked_rejections_13 : ∀ entry ∈ rejected13,
    (((13-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((13 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 13 (by decide)
  simp only [rejected13, rejectionChecks_append,
    show (rejectionChecks 13 rejected13_0) = true from rejection_0, show (rejectionChecks 13 rejected13_1) = true from rejection_1, show (rejectionChecks 13 rejected13_2) = true from rejection_2, Bool.and_true]
