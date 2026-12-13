import TableIntervals

def accepted17 : List (ℕ × ℤ) :=
  [(2,9311702400),
  (3,8328800480),
  (20,9311702400),
  (41,9311702400),
  (44,9311702400),
  (65,9311702400),
  (82,8328800480),
  (83,9311702400)]

def rejected17_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,34918884000),
  (4,14433138720),
  (5,16295479200),
  (6,31426995600),
  (7,6983776800),
  (8,15110353440),
  (9,13993419440),
  (10,7242435200),
  (11,27935107200),
  (12,3491888400),
  (13,340235280),
  (14,698377680),
  (15,27406033200),
  (16,2095133040),
  (17,3957473520),
  (18,1826526240),
  (19,3957473520),
  (21,11174042880),
  (22,6052606560)]

def rejected17_1 : List (ℕ × ℤ) :=
  [(23,9713798640),
  (24,6983776800),
  (25,13302432000),
  (26,17459442000),
  (27,32590958400),
  (28,21416915520),
  (29,3491888400),
  (30,12909405600),
  (31,28210225680),
  (32,29099070000),
  (33,12338005680),
  (34,0),
  (35,1551950400),
  (36,5121436320),
  (37,5819814000),
  (38,3259095840),
  (39,1128148560),
  (40,10475665200),
  (42,22115293200),
  (43,37246809600)]

def rejected17_2 : List (ℕ × ℤ) :=
  [(45,6983776800),
  (46,9741473280),
  (47,3026303280),
  (48,13967553600),
  (49,3957473520),
  (50,1939938000),
  (51,3957473520),
  (52,7449361920),
  (53,30263032800),
  (54,20062486080),
  (55,6877962000),
  (56,2793510720),
  (57,24908803920),
  (58,26771144400),
  (59,2327925600),
  (60,6484935600),
  (61,1629547920),
  (62,6221910240),
  (63,3491888400),
  (64,8613324720)]

def rejected17_3 : List (ℕ × ℤ) :=
  [(66,2793510720),
  (67,3527702640),
  (68,0),
  (69,232792560),
  (70,28569996000),
  (71,19088989920),
  (72,7341919200),
  (73,5121436320),
  (74,31426995600),
  (75,1422621200),
  (76,5793948160),
  (77,4677014160),
  (78,12803590800),
  (79,27935107200),
  (80,3491888400),
  (81,1629547920),
  (84,24443218800)]

def rejected17 : List (ℕ × ℤ) := rejected17_0 ++ rejected17_1 ++ rejected17_2 ++ rejected17_3

theorem checked_keys_17 : (accepted17.map Prod.fst).toFinset ∪
    (rejected17.map Prod.fst).toFinset = Finset.range (5*17) := by
  decide +kernel

theorem period_card_17 : (tablePeriodIntervals 17 accepted17).card = 8 := by
  decide +kernel

theorem admissible_17 : ∀ entry ∈ accepted17, tableEntryAdmissible 17 entry := by
  intro entry member
  simp only [accepted17, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 17 rejected17_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 17 rejected17_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 17 rejected17_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 17 rejected17_3 = true := by
  decide +kernel

theorem checked_rejections_17 : ∀ entry ∈ rejected17,
    (((17-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((17 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 17 (by decide)
  simp only [rejected17, rejectionChecks_append,
    show (rejectionChecks 17 rejected17_0) = true from rejection_0, show (rejectionChecks 17 rejected17_1) = true from rejection_1, show (rejectionChecks 17 rejected17_2) = true from rejection_2, show (rejectionChecks 17 rejected17_3) = true from rejection_3, Bool.and_true]
