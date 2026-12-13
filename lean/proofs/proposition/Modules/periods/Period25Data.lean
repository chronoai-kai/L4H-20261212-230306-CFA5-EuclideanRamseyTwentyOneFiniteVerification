import TableIntervals

def accepted25 : List (ℕ × ℤ) :=
  [(2,12803590800),
  (3,13634992800),
  (4,13501968480),
  (37,12570798240),
  (40,13967553600),
  (85,13967553600),
  (88,12570798240),
  (121,13501968480),
  (122,13634992800),
  (123,12803590800)]

def rejected25_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,53542288800),
  (5,5819814000),
  (6,1163962800),
  (7,23977633680),
  (8,46325719440),
  (9,14019285280),
  (10,11639628000),
  (11,30292131870),
  (12,21289937760),
  (13,3724680960),
  (14,2793510720),
  (15,39574735200),
  (16,41902660800),
  (17,25696717200),
  (18,3491888400),
  (19,1020705840),
  (20,3491888400),
  (21,47722474800),
  (22,7830295200)]

def rejected25_1 : List (ℕ × ℤ) :=
  [(23,24936191280),
  (24,22602041280),
  (25,5819814000),
  (26,17149051920),
  (27,3259095840),
  (28,5587021440),
  (29,491450960),
  (30,2826766800),
  (31,15829894080),
  (32,11406835440),
  (33,1163962800),
  (34,13586620320),
  (35,11639628000),
  (36,15364308960),
  (38,4345461120),
  (39,22115293200),
  (41,32358165840),
  (42,8147739600),
  (43,22157619120),
  (44,19723878720)]

def rejected25_2 : List (ℕ × ℤ) :=
  [(45,2327925600),
  (46,17480604960),
  (47,43066623600),
  (48,2560718160),
  (49,4655851200),
  (50,0),
  (51,7216569360),
  (52,310390080),
  (53,7216569360),
  (54,10475665200),
  (55,2327925600),
  (56,4190266080),
  (57,12761264880),
  (58,3259095840),
  (59,14665931280),
  (60,10475665200),
  (61,36082846800),
  (62,31426995600),
  (63,55870214400),
  (64,51214363200)]

def rejected25_3 : List (ℕ × ℤ) :=
  [(65,16295479200),
  (66,11174042880),
  (67,21649708080),
  (68,16337805120),
  (69,4888643760),
  (70,1163962800),
  (71,18623404800),
  (72,6052606560),
  (73,23822438640),
  (74,21882500640),
  (75,5819814000),
  (76,1629547920),
  (77,13036383360),
  (78,44230586400),
  (79,9332865360),
  (80,5819814000),
  (81,9375191280),
  (82,6941450880),
  (83,1396755360),
  (84,35850054240)]

def rejected25_4 : List (ℕ × ℤ) :=
  [(86,6983776800),
  (87,7061374320),
  (89,13734761040),
  (90,1163962800),
  (91,10094731920),
  (92,465585120),
  (93,17692234560),
  (94,13269175920),
  (95,3990729600),
  (96,8639190560),
  (97,4423058640),
  (98,25839974160),
  (99,9466897440),
  (100,0),
  (101,6497028720),
  (102,4162878720),
  (103,8994258000),
  (104,39574735200),
  (105,4655851200),
  (106,10386129600)]

def rejected25_5 : List (ℕ × ℤ) :=
  [(107,8846117280),
  (108,3402352800),
  (109,45394549200),
  (110,33754921200),
  (111,26305559280),
  (112,19321782480),
  (113,2222110800),
  (114,45423648270),
  (115,17459442000),
  (116,10527396880),
  (117,33522128640),
  (118,1862340480),
  (119,13967553600),
  (120,23279256000),
  (124,33754921200)]

def rejected25 : List (ℕ × ℤ) := rejected25_0 ++ rejected25_1 ++ rejected25_2 ++ rejected25_3 ++ rejected25_4 ++ rejected25_5

theorem checked_keys_25 : (accepted25.map Prod.fst).toFinset ∪
    (rejected25.map Prod.fst).toFinset = Finset.range (5*25) := by
  decide +kernel

theorem period_card_25 : (tablePeriodIntervals 25 accepted25).card = 10 := by
  decide +kernel

theorem admissible_25 : ∀ entry ∈ accepted25, tableEntryAdmissible 25 entry := by
  intro entry member
  simp only [accepted25, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 25 rejected25_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 25 rejected25_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 25 rejected25_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 25 rejected25_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 25 rejected25_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 25 rejected25_5 = true := by
  decide +kernel

theorem checked_rejections_25 : ∀ entry ∈ rejected25,
    (((25-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((25 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 25 (by decide)
  simp only [rejected25, rejectionChecks_append,
    show (rejectionChecks 25 rejected25_0) = true from rejection_0, show (rejectionChecks 25 rejected25_1) = true from rejection_1, show (rejectionChecks 25 rejected25_2) = true from rejection_2, show (rejectionChecks 25 rejected25_3) = true from rejection_3, show (rejectionChecks 25 rejected25_4) = true from rejection_4, show (rejectionChecks 25 rejected25_5) = true from rejection_5, Bool.and_true]
