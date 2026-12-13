import TableIntervals

def accepted24 : List (ℕ × ℤ) :=
  [(2,11639628000),
  (4,11174042880),
  (116,11174042880),
  (118,11639628000)]

def rejected24_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,51214363200),
  (3,9976824000),
  (5,0),
  (6,0),
  (7,23279256000),
  (8,1862340480),
  (9,11872420560),
  (10,0),
  (11,22496226480),
  (12,0),
  (13,4423058640),
  (14,465585120),
  (15,0),
  (16,0),
  (17,4655851200),
  (18,14719652640),
  (19,23279256000),
  (20,0),
  (21,3237932880)]

def rejected24_1 : List (ℕ × ℤ) :=
  [(22,24337404000),
  (23,21882500640),
  (24,5587021440),
  (25,0),
  (26,2793510720),
  (27,4888643760),
  (28,20570397120),
  (29,32590958400),
  (30,0),
  (31,8613324720),
  (32,0),
  (33,36506106000),
  (34,931170240),
  (35,0),
  (36,2793510720),
  (37,23279256000),
  (38,2793510720),
  (39,32823750960),
  (40,9311702400),
  (41,4655851200)]

def rejected24_2 : List (ℕ × ℤ) :=
  [(42,3682355040),
  (43,3259095840),
  (44,38347283520),
  (45,0),
  (46,2793510720),
  (47,4655851200),
  (48,0),
  (49,6750984240),
  (50,0),
  (51,6285399120),
  (52,9311702400),
  (53,1396755360),
  (54,20020160160),
  (55,1880247600),
  (56,1862340480),
  (57,8380532160),
  (58,7449361920),
  (59,32590958400),
  (60,0),
  (61,51214363200)]

def rejected24_3 : List (ℕ × ℤ) :=
  [(62,16761064320),
  (63,8380532160),
  (64,0),
  (65,13519875600),
  (66,7914947040),
  (67,1862340480),
  (68,18623404800),
  (69,6285399120),
  (70,0),
  (71,21184122960),
  (72,5587021440),
  (73,1396755360),
  (74,12105213120),
  (75,0),
  (76,29035581120),
  (77,4655851200),
  (78,12062887200),
  (79,4190266080),
  (80,0),
  (81,32823750960)]

def rejected24_4 : List (ℕ × ℤ) :=
  [(82,1862340480),
  (83,4655851200),
  (84,2793510720),
  (85,0),
  (86,2793510720),
  (87,36506106000),
  (88,1862340480),
  (89,19321782480),
  (90,0),
  (91,51214363200),
  (92,7364710080),
  (93,4888643760),
  (94,25141596480),
  (95,0),
  (96,0),
  (97,6052606560),
  (98,3597703200),
  (99,3237932880),
  (100,0),
  (101,4655851200)]

def rejected24_5 : List (ℕ × ℤ) :=
  [(102,13215454560),
  (103,7449361920),
  (104,1862340480),
  (105,0),
  (106,1396755360),
  (107,4655851200),
  (108,0),
  (109,5438880720),
  (110,0),
  (111,11872420560),
  (112,0),
  (113,4655851200),
  (114,0),
  (115,0),
  (117,9976824000),
  (119,32590958400)]

def rejected24 : List (ℕ × ℤ) := rejected24_0 ++ rejected24_1 ++ rejected24_2 ++ rejected24_3 ++ rejected24_4 ++ rejected24_5

theorem checked_keys_24 : (accepted24.map Prod.fst).toFinset ∪
    (rejected24.map Prod.fst).toFinset = Finset.range (5*24) := by
  decide +kernel

theorem period_card_24 : (tablePeriodIntervals 24 accepted24).card = 4 := by
  decide +kernel

theorem admissible_24 : ∀ entry ∈ accepted24, tableEntryAdmissible 24 entry := by
  intro entry member
  simp only [accepted24, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 24 rejected24_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 24 rejected24_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 24 rejected24_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 24 rejected24_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 24 rejected24_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 24 rejected24_5 = true := by
  decide +kernel

theorem checked_rejections_24 : ∀ entry ∈ rejected24,
    (((24-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((24 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 24 (by decide)
  simp only [rejected24, rejectionChecks_append,
    show (rejectionChecks 24 rejected24_0) = true from rejection_0, show (rejectionChecks 24 rejected24_1) = true from rejection_1, show (rejectionChecks 24 rejected24_2) = true from rejection_2, show (rejectionChecks 24 rejected24_3) = true from rejection_3, show (rejectionChecks 24 rejected24_4) = true from rejection_4, show (rejectionChecks 24 rejected24_5) = true from rejection_5, Bool.and_true]
