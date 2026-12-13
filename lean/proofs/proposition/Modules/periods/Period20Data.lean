import TableIntervals

def accepted20 : List (ℕ × ℤ) :=
  []

def rejected20_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,41902660800),
  (2,11174042880),
  (3,9311702400),
  (4,4655851200),
  (5,0),
  (6,18623404800),
  (7,37246809600),
  (8,9311702400),
  (9,23554374480),
  (10,0),
  (11,3026303280),
  (12,31659788160),
  (13,32590958400),
  (14,4655851200),
  (15,12266377200),
  (16,2793510720),
  (17,37246809600),
  (18,30516988320),
  (19,2327925600)]

def rejected20_1 : List (ℕ × ℤ) :=
  [(20,4655851200),
  (21,3026303280),
  (22,931170240),
  (23,28367436240),
  (24,2261413440),
  (25,0),
  (26,18623404800),
  (27,11660790960),
  (28,9311702400),
  (29,11406835440),
  (30,2327925600),
  (31,18623404800),
  (32,13967553600),
  (33,24908803920),
  (34,4655851200),
  (35,3068629200),
  (36,1862340480),
  (37,2560718160),
  (38,32590958400),
  (39,12803590800)]

def rejected20_2 : List (ℕ × ℤ) :=
  [(40,0),
  (41,4888643760),
  (42,13967553600),
  (43,2793510720),
  (44,1862340480),
  (45,16683466800),
  (46,752099040),
  (47,12570798240),
  (48,8380532160),
  (49,27935107200),
  (50,0),
  (51,41902660800),
  (52,13036383360),
  (53,7914947040),
  (54,1110241440),
  (55,6595789200),
  (56,931170240),
  (57,465585120),
  (58,9311702400),
  (59,10010080080)]

def rejected20_3 : List (ℕ × ℤ) :=
  [(60,4655851200),
  (61,10475665200),
  (62,37246809600),
  (63,20718537840),
  (64,4655851200),
  (65,10052406000),
  (66,2793510720),
  (67,29564655120),
  (68,9311702400),
  (69,4655851200),
  (70,2327925600),
  (71,11872420560),
  (72,931170240),
  (73,7004939760),
  (74,4655851200),
  (75,0),
  (76,3192583680),
  (77,33023287440),
  (78,6518191680),
  (79,16062686640)]

def rejected20_4 : List (ℕ × ℤ) :=
  [(80,0),
  (81,931170240),
  (82,35172839520),
  (83,32590958400),
  (84,3724680960),
  (85,11012878800),
  (86,5587021440),
  (87,37246809600),
  (88,27003936960),
  (89,4655851200),
  (90,0),
  (91,37521928080),
  (92,13967553600),
  (93,32590958400),
  (94,4655851200),
  (95,0),
  (96,18623404800),
  (97,13967553600),
  (98,6518191680),
  (99,27935107200)]

def rejected20 : List (ℕ × ℤ) := rejected20_0 ++ rejected20_1 ++ rejected20_2 ++ rejected20_3 ++ rejected20_4

theorem checked_keys_20 : (accepted20.map Prod.fst).toFinset ∪
    (rejected20.map Prod.fst).toFinset = Finset.range (5*20) := by
  decide +kernel

theorem period_card_20 : (tablePeriodIntervals 20 accepted20).card = 0 := by
  decide +kernel

theorem admissible_20 : ∀ entry ∈ accepted20, tableEntryAdmissible 20 entry := by
  simp [accepted20]

private theorem rejection_0 : rejectionChecks 20 rejected20_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 20 rejected20_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 20 rejected20_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 20 rejected20_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 20 rejected20_4 = true := by
  decide +kernel

theorem checked_rejections_20 : ∀ entry ∈ rejected20,
    (((20-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((20 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 20 (by decide)
  simp only [rejected20, rejectionChecks_append,
    show (rejectionChecks 20 rejected20_0) = true from rejection_0, show (rejectionChecks 20 rejected20_1) = true from rejection_1, show (rejectionChecks 20 rejected20_2) = true from rejection_2, show (rejectionChecks 20 rejected20_3) = true from rejection_3, show (rejectionChecks 20 rejected20_4) = true from rejection_4, Bool.and_true]
