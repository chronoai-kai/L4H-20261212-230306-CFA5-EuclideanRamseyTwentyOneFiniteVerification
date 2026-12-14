import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 581981400 (.node 301260960 (.leaf 0) (.leaf 465585120)) (.node 752099040 (.leaf 698377680) (.leaf 872972100))) (.node 1629547920 (.node 1177656480 (.leaf 1076665590) (.leaf 1269777600)) (.node 1862340480 (.leaf 1777688640) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3142699560 (.node 2357024670 (.node 2292111360 (.leaf 2285599680) (.leaf 2327925600)) (.node 2793510720 (.leaf 2560718160) .empty)) (.node 3724680960 (.node 3479636160 (.leaf 3259095840) (.leaf 3637383750)) (.node 3841077240 (.leaf 3832123680) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2153331180 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5375391840 (.node 4917742830 (.node 4655851200 (.leaf 4423058640) (.leaf 4888643760)) (.node 5372136000 (.leaf 5121436320) .empty)) (.node 5883302880 (.node 5587021440 (.leaf 5470625160) (.leaf 5703417720)) (.node 6198101910 (.leaf 6052606560) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6750984240 (.node 6401795400 (.leaf 6391213920) (.leaf 6689723040)) (.node 6912148320 (.leaf 6899124960) .empty)) (.node 7682154480 (.node 7413547680 (.leaf 7175488320) (.leaf 7449361920)) (.node 8380532160 (.leaf 8051883840) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6285399120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4190266080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9988917120 (.node 9311702400 (.node 8953560000 (.leaf 8928279360) (.leaf 8962513560)) (.node 9777287520 (.leaf 9544494960) (.leaf 9804674880))) (.node 10496828160 (.node 10242872640 (.leaf 10010080080) (.leaf 10493572320)) (.node 11004739200 (.leaf 10708457760) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12105213120 (.node 11639628000 (.node 11406835440 (.leaf 11198547360) (.leaf 11523231720)) (.node 12033584640 (.leaf 11872420560) .empty)) (.node 26072766720 (.node 25839974160 (.leaf 12803590800) (.leaf 26014568580)) (.node 26305559280 (.leaf 26182316160) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11174042880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 27469522080 (.node 27058711680 (.node 26636369760 (.leaf 26538351840) (.leaf 27003936960)) (.node 27294927660 (.leaf 27236729520) .empty)) (.node 28443018240 (.node 27935107200 (.leaf 27585918360) (.leaf 28400692320)) (.node 28866277440 (.leaf 28575286740) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 29855645820 (.node 29564655120 (.node 29331862560 (.leaf 29099070000) (.leaf 29475119520)) (.node 29846456640 (.leaf 29797447680) .empty)) (.node 30263032800 (.node 30030240240 (.leaf 29976518880) (.leaf 30146636520)) (.node 30961410480 (.leaf 30728617920) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 28950929280 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 26395094880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8846117280 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 32358165840 (.node 31659788160 (.node 31426995600 (.leaf 31194203040) (.leaf 31516531200)) (.node 32040721440 (.leaf 31892580720) (.leaf 32125373280))) (.node 33056543520 (.node 32548632480 (.leaf 32416363980) (.leaf 32590958400)) (.node 33522128640 (.leaf 33405732360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 34596555840 (.node 33987713760 (.node 33754921200 (.leaf 33696723060) (.leaf 33932939040)) (.node 34453298880 (.leaf 34355280960) .empty)) (.node 34977082140 (.node 34802487720 (.leaf 34686091440) (.leaf 34809334560)) (.node 35384469120 (.leaf 35151676560) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 33564454560 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 36654246720 (.node 36136568160 (.node 35966450520 (.leaf 35850054240) (.leaf 36082846800)) (.node 36315639360 (.leaf 36257441220) .empty)) (.node 37246809600 (.node 37014017040 (.leaf 36781224480) (.leaf 37162157760)) (.node 37565367840 (.leaf 37537800300) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 38643564960 (.node 37945187280 (.node 37712394720 (.leaf 37676580480) (.leaf 37741493790)) (.node 38527168680 (.leaf 38177979840) .empty)) (.node 39216592800 (.node 39021852870 (.leaf 38818159380) (.leaf 39109150080)) (.node 39574735200 (.leaf 39225546360) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 37670068800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 35685730080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 41204283120 (.node 40505905440 (.node 40273112880 (.leaf 40040320320) (.leaf 40302211950)) (.node 40971490560 (.leaf 40756605120) (.leaf 41087886840))) (.node 41582571030 (.node 41267772000 (.leaf 41258004480) (.leaf 41437075680)) (.node 41683561920 (.leaf 41669868240) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 42601038480 (.node 42283594080 (.node 42074192160 (.leaf 41786264520) (.leaf 42135453360)) (.node 42559957440 (.leaf 42368245920) .empty)) (.node 43066623600 (.node 42833831040 (.leaf 42798016800) (.leaf 42862930110)) (.node 43436352960 (.leaf 43299416160) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 41775683040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 45161756640 (.node 44346982680 (.node 44312748480 (.leaf 44230586400) (.leaf 44338029120)) (.node 44928964080 (.leaf 44696171520) .empty)) (.node 45627341760 (.node 45373386240 (.leaf 45284279040) (.leaf 45394549200)) (.node 45881297280 (.leaf 45878041440) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 47256889680 (.node 46897119360 (.node 46558512000 (.leaf 46389208320) (.leaf 46791304560)) (.node 47024097120 (.leaf 46907700840) .empty)) (.node 48886437600 (.node 47489682240 (.leaf 47418053760) (.leaf 48188059920)) (.node 49352022720 (.leaf 48958066080) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 46092926880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 43765001280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 39807527760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 31136004900 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 50748778080 (.node 50283192960 (.node 49817607840 (.leaf 49793103360) (.leaf 49986911520)) (.node 50494822560 (.leaf 50310580320) (.leaf 50498078400))) (.node 51679948320 (.node 51186975840 (.leaf 51002733600) (.leaf 51214363200)) (.node 52038090720 (.leaf 52029137160) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 53542288800 (.node 52939766880 (.node 52539490080 (.leaf 52145533440) (.leaf 52611118560)) (.node 53309496240 (.leaf 53003190240) .empty)) (.node 54473459040 (.node 54079502400 (.leaf 54007873920) (.leaf 54240666480)) (.node 54600436800 (.leaf 54589855320) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 52063371360 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 56073907890 (.node 55616258880 (.node 55108347840 (.leaf 54939044160) (.leaf 55404629280)) (.node 55870214400 (.leaf 55619514720) .empty)) (.node 56801384640 (.node 56335799520 (.leaf 56103006960) (.leaf 56568592080)) (.node 57159527040 (.leaf 57150573480) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58634626050 (.node 57848951160 (.node 57512014560 (.leaf 57354266970) (.leaf 57732554880)) (.node 58430932560 (.leaf 58198140000) .empty)) (.node 58896517680 (.node 58699539360 (.leaf 58663725120) (.leaf 58706051040)) (.node 59129310240 (.leaf 58937598720) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 57266969760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 54706251600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 60229784160 (.node 59813994240 (.node 59711291640 (.leaf 59362102800) (.leaf 59721873120)) (.node 60060480480 (.leaf 59914985130) (.leaf 60118678620))) (.node 60526065600 (.node 60293273040 (.leaf 60239551680) (.leaf 60409669320)) (.node 60722101440 (.leaf 60690389760) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 61779564000 (.node 61457235840 (.node 61224443280 (.leaf 61195344210) (.leaf 61399037700)) (.node 61690028400 (.leaf 61566785280) .empty)) (.node 62679396780 (.node 62388406080 (.leaf 61922820960) (.leaf 62621198640)) (.node 62970387480 (.leaf 62853991200) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 60991650720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 64335398400 (.node 63959755860 (.node 63820975680 (.leaf 63785161440) (.leaf 63827487360)) (.node 64250746560 (.leaf 64134350280) .empty)) (.node 65181916800 (.node 64716331680 (.leaf 64483539120) (.leaf 64949124240)) (.node 65240114940 (.leaf 65230925760) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 66578672160 (.node 66113087040 (.node 65531105640 (.leaf 65414709360) (.leaf 65647501920)) (.node 66520474020 (.leaf 66345879600) .empty)) (.node 67509842400 (.node 66901000320 (.leaf 66811464720) (.leaf 67044257280)) (.node 67742634960 (.leaf 67564617120) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 65360988000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 63319576320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 59213962080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 69139390320 (.node 68790201480 (.node 67975427520 (.leaf 67933101600) (.leaf 68441012640)) (.node 68948923680 (.leaf 68906597760) (.leaf 69081192180))) (.node 69981024960 (.node 69372182880 (.leaf 69317408160) (.leaf 69837768000)) (.node 70193803680 (.leaf 70070560560) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 71641910340 (.node 71350919640 (.node 70768938240 (.leaf 70536145680) (.leaf 71234523360)) (.node 71521037280 (.leaf 71467315920) .empty)) (.node 72398486160 (.node 72038715840 (.leaf 71700108480) (.leaf 72165693600)) (.node 72631278720 (.leaf 72546626880) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 70361551260 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74028034080 (.node 73096863840 (.node 73054537920 (.leaf 72949836960) (.leaf 73061049600)) (.node 73911637800 (.leaf 73562448960) .empty)) (.node 74493619200 (.node 74260826640 (.leaf 74202628500) (.leaf 74406321990)) (.node 74959204320 (.leaf 74601061920) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76159923840 (.node 75657582000 (.node 75424789440 (.leaf 75191996880) (.leaf 75482987580)) (.node 75890374560 (.leaf 75686681070) .empty)) (.node 76588752240 (.node 76355959680 (.leaf 76191635520) (.leaf 76472355960)) (.node 76652241120 (.leaf 76642473600) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75102461280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 72922269420 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 77752715040 (.node 77160152160 (.node 77054337360 (.leaf 76967040150) (.leaf 77068031040)) (.node 77519922480 (.leaf 77170733640) (.leaf 77668063200))) (.node 78218300160 (.node 77985507600 (.leaf 77944426560) (.leaf 78182485920)) (.node 78451092720 (.leaf 78247399230) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 79722498240 (.node 79149470400 (.node 78820822080 (.leaf 78800281560) (.leaf 79033074120)) (.node 79615055520 (.leaf 79527758310) .empty)) (.node 80546225760 (.node 80080640640 (.leaf 79731451800) (.leaf 80313433200)) (.node 80779018320 (.leaf 80668748160) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 78683885280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82281588480 (.node 81773677440 (.node 81265766400 (.leaf 81262510560) (.leaf 81477396000)) (.node 82175773680 (.leaf 81942981120) .empty)) (.node 82802522880 (.node 82408566240 (.leaf 82292169960) (.leaf 82641358800)) (.node 83339736480 (.leaf 82874151360) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85202076960 (.node 84736491840 (.node 84270906720 (.leaf 83878835040) (.leaf 84342535200)) (.node 84852888120 (.leaf 84818653920) .empty)) (.node 85879291680 (.node 85667662080 (.leaf 85371380640) (.leaf 85695049440)) (.node 86133247200 (.leaf 85882547520) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 83572529040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81011810880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 76821544800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 67800833100 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 49468419000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 63 76 34918884000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (76 * (maximumGapScale / 10) : ℕ) 86133247200 =
      [0, 0, 6983776800, 6983776800, 9311702400, 19554575040, 19554575040, 22348085760, 22348085760, 42833831040, 42833831040, 50283192960, 50283192960, 85202076960, 85202076960, 105687822240, 105687822240, 138278780640, 138278780640, 143400216960, 143400216960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 76 86133247200 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 63 76 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 63 76 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 63 76 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 63 76 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 63 76 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 63 76 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 63 76 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 63 76 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 63 76 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 63 76 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 63 76 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 63 76 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 63 76 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 63 76 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 63 76 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 63 76 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 63 76 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 63 76 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 63 76 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 63 76 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 63 76 20 phases = true := by
  decide +kernel

theorem exactSample_63_76 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 63 76 (by decide) 34918884000 86133247200 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
