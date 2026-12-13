import TableIntervals

def accepted21 : List (ℕ × ℤ) :=
  [(2,10681070400),
  (3,10475665200),
  (4,11037106080),
  (8,11639628000),
  (24,11174042880),
  (31,10475665200),
  (74,10475665200),
  (81,11174042880),
  (97,11639628000),
  (101,11037106080),
  (102,10475665200),
  (103,10681070400)]

def rejected21_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,44230586400),
  (5,1163962800),
  (6,12570798240),
  (7,1629547920),
  (9,19321782480),
  (10,18200145600),
  (11,18080222160),
  (12,1396755360),
  (13,31194203040),
  (14,0),
  (15,3491888400),
  (16,680470560),
  (17,2095133040),
  (18,38410772400),
  (19,31553973360),
  (20,0),
  (21,4888643760),
  (22,3433690260),
  (23,1396755360)]

def rejected21_1 : List (ℕ × ℤ) :=
  [(25,1163962800),
  (26,13501968480),
  (27,7682154480),
  (28,0),
  (29,31215366000),
  (30,0),
  (32,3259095840),
  (33,698377680),
  (34,29331862560),
  (35,8147739600),
  (36,18919686240),
  (37,16316642160),
  (38,931170240),
  (39,1920538620),
  (40,33754921200),
  (41,13269175920),
  (42,0),
  (43,5354228880),
  (44,15131516400),
  (45,3491888400)]

def rejected21_2 : List (ℕ × ℤ) :=
  [(46,2793510720),
  (47,3724680960),
  (48,10412176320),
  (49,1629547920),
  (50,6750984240),
  (51,6983776800),
  (52,26771144400),
  (53,46558512000),
  (54,17459442000),
  (55,7914947040),
  (56,0),
  (57,14031042480),
  (58,3957473520),
  (59,232792560),
  (60,0),
  (61,9311702400),
  (62,10242872640),
  (63,4888643760),
  (64,11174042880),
  (65,39574735200)]

def rejected21_3 : List (ℕ × ℤ) :=
  [(66,22522680180),
  (67,1629547920),
  (68,8126576640),
  (69,5523532560),
  (70,0),
  (71,28167899760),
  (72,5587021440),
  (73,6285399120),
  (75,3491888400),
  (76,32379328800),
  (77,1629547920),
  (78,2793510720),
  (79,10941250320),
  (80,0),
  (82,6285399120),
  (83,16702866180),
  (84,0),
  (85,1163962800),
  (86,37373787360),
  (87,34918884000)]

def rejected21_4 : List (ℕ × ℤ) :=
  [(88,22348085760),
  (89,8864024400),
  (90,0),
  (91,1629547920),
  (92,30030240240),
  (93,23046463440),
  (94,6362996640),
  (95,6243073200),
  (96,931170240),
  (98,0),
  (99,698377680),
  (100,0),
  (104,29099070000)]

def rejected21 : List (ℕ × ℤ) := rejected21_0 ++ rejected21_1 ++ rejected21_2 ++ rejected21_3 ++ rejected21_4

theorem checked_keys_21 : (accepted21.map Prod.fst).toFinset ∪
    (rejected21.map Prod.fst).toFinset = Finset.range (5*21) := by
  decide +kernel

theorem period_card_21 : (tablePeriodIntervals 21 accepted21).card = 12 := by
  decide +kernel

theorem admissible_21 : ∀ entry ∈ accepted21, tableEntryAdmissible 21 entry := by
  intro entry member
  simp only [accepted21, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 21 rejected21_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 21 rejected21_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 21 rejected21_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 21 rejected21_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 21 rejected21_4 = true := by
  decide +kernel

theorem checked_rejections_21 : ∀ entry ∈ rejected21,
    (((21-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((21 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 21 (by decide)
  simp only [rejected21, rejectionChecks_append,
    show (rejectionChecks 21 rejected21_0) = true from rejection_0, show (rejectionChecks 21 rejected21_1) = true from rejection_1, show (rejectionChecks 21 rejected21_2) = true from rejection_2, show (rejectionChecks 21 rejected21_3) = true from rejection_3, show (rejectionChecks 21 rejected21_4) = true from rejection_4, Bool.and_true]
