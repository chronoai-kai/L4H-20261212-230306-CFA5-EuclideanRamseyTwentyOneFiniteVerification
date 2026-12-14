import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 801841040 (.node 465585120 (.node 365816880 (.node 317444400 (.leaf 155195040) .empty) (.leaf 451891440)) (.node 600359760 (.leaf 581981400) (.leaf 724243520))) (.node 1729316160 (.node 1290940560 (.node 1163962800 (.leaf 1008767760) .empty) (.leaf 1363499280)) (.node 1939938000 (.leaf 1862340480) (.leaf 1951876080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2871108240 (.node 2586584000 (.node 2327925600 (.node 2264436720 (.leaf 2017535520) .empty) (.leaf 2444321880)) (.node 2726998560 (.leaf 2715913200) (.leaf 2834591760))) (.node 3591656640 (.node 3233230000 (.leaf 3092815440) (.leaf 3491888400)) (.node 3879876000 (.leaf 3724680960) (.leaf 4042125360))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1987690320 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5088180240 (.node 4589339040 (.node 4371326960 (.node 4306662360 (.leaf 4190266080) .empty) (.leaf 4448924480)) (.node 4888643760 (.leaf 4733448720) (.leaf 5015621520))) (.node 5664618960 (.node 5587021440 (.leaf 5217292080) (.leaf 5640742800)) (.node 5712371280 (.leaf 5676557040) (.leaf 5742216480))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6957910960 (.node 6440594160 (.node 6169002840 (.node 6052606560 (.leaf 5989117680) .empty) (.leaf 6260894640)) (.node 6559272720 (.leaf 6451679520) (.leaf 6595789200))) (.node 7604556960 (.node 7216569360 (.leaf 6962613840) (.leaf 7449361920)) (.node 7815178800 (.leaf 7740352620) (.leaf 7914947040))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5878012140 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4090497840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8941973040 (.node 8613324720 (.node 8314020000 (.node 8196748560 (.leaf 8096007920) .empty) (.leaf 8458129680)) (.node 8742653920 (.leaf 8740302480) (.leaf 8812861200))) (.node 9401238000 (.node 9365423760 (.node 9329609520 (.leaf 9311702400) .empty) (.leaf 9389299920)) (.node 9713798640 (.leaf 9602693100) (.leaf 9777287520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11465033580 (.node 10941250320 (.node 10604994400 (.node 10320470160 (.leaf 10176360480) .empty) (.leaf 10687294800)) (.node 11324673360 (.leaf 11174042880) (.leaf 11406835440))) (.node 11756024280 (.node 11562030480 (.leaf 11539859760) (.leaf 11639628000)) (.node 12038700960 (.leaf 11820688880) (.leaf 12182810640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9893683800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13501968480 (.node 13090104720 (.node 13036383360 (.node 12537542160 (.leaf 12467334880) .empty) (.leaf 13054290480)) (.node 13327374060 (.leaf 13113980880) (.leaf 13438479600))) (.node 13857283440 (.node 13707373680 (.leaf 13535224560) (.leaf 13734761040)) (.node 14045151120 (.leaf 13901041440) (.leaf 14252077840))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16262223120 (.node 15385471920 (.node 15264540720 (.node 15049354320 (.leaf 14898723840) .empty) (.leaf 15286711440)) (.node 15793137360 (.leaf 15545369840) (.leaf 16062686640))) (.node 16778971440 (.node 16743157200 (.leaf 16683466800) (.leaf 16761064320)) (.node 16838661840 (.leaf 16814785680) (.leaf 17163160560))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14411975760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12338005680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8031343320 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 37738260560 (.node 18235417200 (.node 17976758800 (.node 17459442000 (.leaf 17432054640) .empty) (.leaf 18136656720)) (.node 37379833920 (.leaf 18623404800) (.leaf 37479602160))) (.node 38527168680 (.node 38177979840 (.node 38100382320 (.leaf 37878675120) .empty) (.leaf 38255577360)) (.node 38643564960 (.leaf 38582303760) (.leaf 38876357520))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 40040320320 (.node 39177618480 (.node 39019614480 (.node 38983800240 (.leaf 38953955040) .empty) (.leaf 39031552560)) (.node 39680550000 (.leaf 39242174400) (.leaf 39807527760))) (.node 40428307920 (.node 40273112880 (.leaf 40169649520) (.leaf 40389509160)) (.node 40519599120 (.leaf 40505905440) (.leaf 40605673680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 38947986000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 41960858940 (.node 41603356080 (.node 41204283120 (.node 41104514880 (.leaf 40816295520) .empty) (.leaf 41462941520)) (.node 41669868240 (.leaf 41627542320) (.leaf 41902660800))) (.node 42636852720 (.node 42368245920 (.leaf 42251849640) (.leaf 42601038480)) (.node 42678636000 (.leaf 42672666960) (.leaf 42708481200))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 44114190120 (.node 43765001280 (.node 43405230960 (.node 42966855360 (.leaf 42902299440) .empty) (.leaf 43532208720)) (.node 43894330480 (.leaf 43823199420) (.leaf 43964537760))) (.node 44378727120 (.node 44242838640 (.leaf 44152988880) (.leaf 44330354640)) (.node 44829195840 (.leaf 44540976480) (.leaf 44928964080))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 42756233520 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 40654046160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 46178692560 (.node 45627341760 (.node 45352223280 (.node 45328037040 (.leaf 45284999760) .empty) (.leaf 45394549200)) (.node 45826878240 (.leaf 45685539900) (.leaf 45976530600))) (.node 46403316960 (.node 46361533680 (.leaf 46325719440) (.leaf 46397347920)) (.node 47101694640 (.leaf 46480914480) (.leaf 47256889680))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 48653645040 (.node 47838871080 (.node 47667700080 (.node 47619011440 (.leaf 47547880380) .empty) (.leaf 47689218720)) (.node 48103408080 (.leaf 47877669840) (.leaf 48265657440))) (.node 49052718000 (.node 48912303440 (.leaf 48834705920) (.leaf 49009680720)) (.node 49119230160 (.leaf 49076904240) (.leaf 49352022720))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 47489682240 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 51214363200 (.node 50127997920 (.node 50086214640 (.node 50050400400 (.leaf 49551559200) .empty) (.leaf 50122028880)) (.node 50826375600 (.leaf 50697046400) (.leaf 50981570640))) (.node 51839227440 (.node 51392381040 (.leaf 51343692400) (.leaf 51413899680)) (.node 52378326000 (.leaf 51990338400) (.leaf 52481789360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 53775081360 (.node 53076703680 (.node 52801585200 (.node 52777398960 (.leaf 52611118560) .empty) (.leaf 52843911120)) (.node 53697483840 (.leaf 53276240160) (.leaf 53739267120))) (.node 54473459040 (.node 53852678880 (.leaf 53810895600) (.leaf 54273922560)) (.node 54706251600 (.leaf 54551056560) (.leaf 54748577520))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 52559386880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 49410220860 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 45187622480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17259905520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 56206470320 (.node 55559824320 (.node 55138580640 (.node 55068373360 (.leaf 54939044160) .empty) (.leaf 55171836720)) (.node 56136263040 (.leaf 55715019360) (.leaf 56157781680))) (.node 56723787120 (.node 56526266160 (.node 56502079920 (.leaf 56335799520) .empty) (.leaf 56568592080)) (.node 56853116320 (.leaf 56801384640) (.leaf 57422164800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 59284505280 (.node 58473258480 (.node 58198140000 (.node 57998603520 (.leaf 57499762320) .empty) (.leaf 58430932560)) (.node 58715456800 (.leaf 58497444720) (.leaf 58896517680))) (.node 59860944000 (.node 59446754640 (.leaf 59435616240) (.leaf 59672492880)) (.node 59931151280 (.leaf 59882462640) (.leaf 60002282340))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 57463948080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 61573632120 (.node 61152814800 (.node 60577797280 (.node 60448468080 (.leaf 60293273040) .empty) (.leaf 61146845760)) (.node 61224443280 (.leaf 61188629040) (.leaf 61371470160))) (.node 62155613520 (.node 61864622820 (.leaf 61723284480) (.leaf 61922820960)) (.node 62222125680 (.leaf 62197939440) (.leaf 62265162960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 63726963300 (.node 63397173840 (.node 63171435600 (.node 63009186240 (.leaf 62621198640) .empty) (.leaf 63219808080)) (.node 63585624960 (.leaf 63435972600) (.leaf 63655832240))) (.node 64583307360 (.node 64017954000 (.leaf 63785161440) (.leaf 64173149040)) (.node 64793929200 (.leaf 64647863280) (.leaf 64841681520))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 62362540240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 60060480480 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 65922620400 (.node 65447965440 (.node 64949124240 (.node 64913310000 (.leaf 64877495760) .empty) (.leaf 65298313080)) (.node 65647501920 (.leaf 65589303780) (.leaf 65880294480))) (.node 66345879600 (.node 65989843920 (.leaf 65946806640) (.leaf 66087221200)) (.node 66733867200 (.leaf 66445647840) (.leaf 66896116560))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 67869612720 (.node 67380513200 (.node 67121854800 (.node 67044257280 (.leaf 67032005040) .empty) (.leaf 67160653560)) (.node 67509842400 (.leaf 67451644260) (.leaf 67742634960))) (.node 68566362480 (.node 68372544240 (.leaf 68307988320) (.leaf 68518610160)) (.node 68602176720 (.leaf 68596207680) (.leaf 68673805200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 66944489040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 69811902160 (.node 69372182880 (.node 69139390320 (.node 69022994040 (.leaf 68967858960) .empty) (.leaf 69294585360)) (.node 69647301360 (.leaf 69604975440) (.leaf 69671487600))) (.node 70620797520 (.node 70170328800 (.leaf 70070560560) (.leaf 70458548160)) (.node 70755244560 (.leaf 70669170000) (.leaf 70768938240))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 72291043440 (.node 71594293680 (.node 71312120880 (.node 71234523360 (.leaf 71105194160) .empty) (.leaf 71467315920)) (.node 72243291120 (.leaf 72032669280) (.leaf 72255229200))) (.node 72567789840 (.node 72326857680 (.leaf 72320888640) (.leaf 72398486160)) (.node 72747675000 (.leaf 72631278720) (.leaf 72889937120))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 70885334520 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 68906597760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 64871526720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 74345478480 (.node 73795241520 (.node 73396168560 (.node 73174461360 (.leaf 73137944880) .empty) (.leaf 73536583120)) (.node 74028034080 (.leaf 73895009760) (.leaf 74183229120))) (.node 74628393840 (.node 74493619200 (.node 74479925520 (.leaf 74393850960) .empty) (.leaf 74610015480)) (.node 74892692160 (.leaf 74752277600) (.leaf 75036801840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 76045569600 (.node 75944095920 (.node 75757350240 (.node 75391533360 (.leaf 75318974640) .empty) (.leaf 75890374560)) (.node 75979910160 (.leaf 75967972080) (.leaf 76015724400))) (.node 76564247760 (.node 76355959680 (.leaf 76292470800) (.leaf 76472355960)) (.node 76743947280 (.leaf 76614618080) (.leaf 76755032640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 75191996880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 78218300160 (.node 77752715040 (.node 77261264080 (.node 77120849520 (.leaf 76899142320) .empty) (.leaf 77519922480)) (.node 78043705740 (.leaf 77907910080) (.leaf 78118531920))) (.node 78761482800 (.node 78399361040 (.leaf 78334696440) (.leaf 78617373120)) (.node 79043655600 (.leaf 78916677840) (.leaf 79116214320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80197036920 (.node 79770250560 (.node 79692653040 (.node 79668776880 (.leaf 79615055520) .empty) (.leaf 79704591120)) (.node 80017151760 (.leaf 79906046220) (.leaf 80080640640))) (.node 80985945040 (.node 80623823280 (.leaf 80479713600) (.leaf 80908347520)) (.node 81244603440 (.leaf 80990647920) (.leaf 81477396000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 79245326160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 76862625840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82641358800 (.node 82124042000 (.node 81942981120 (.node 81843212880 (.leaf 81768386700) .empty) (.leaf 82059377400)) (.node 82342054080 (.leaf 82224782640) (.leaf 82486163760))) (.node 82970007120 (.node 82770688000 (.leaf 82768336560) (.leaf 82840895280)) (.node 83357643600 (.leaf 83339736480) (.leaf 83393457840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 84160636560 (.node 83805321600 (.node 83630727180 (.node 83572529040 (.leaf 83429272080) .empty) (.leaf 83741832720)) (.node 83921717880 (.leaf 83838577680) (.leaf 84038114160))) (.node 84633028480 (.node 84348504240 (.leaf 84204394560) (.leaf 84555430960)) (.node 85202076960 (.leaf 84715328880) (.leaf 85352707440))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 83417334000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 86565576240 (.node 85848722960 (.node 85667662080 (.node 85590064560 (.leaf 85567893840) .empty) (.leaf 85688825040)) (.node 86210844720 (.leaf 86066735040) (.leaf 86366039760))) (.node 87082324560 (.node 87046510320 (.leaf 86986819920) (.leaf 87064417440)) (.node 87142014960 (.leaf 87118138800) (.leaf 87466513680))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 89573403920 (.node 88538770320 (.node 88280111920 (.node 87762795120 (.leaf 87735407760) .empty) (.leaf 88440009840)) (.node 89314745520 (.leaf 88926757920) (.leaf 89413506000))) (.node 90290257200 (.node 90090720720 (.leaf 89821171440) (.leaf 90118108080)) (.node 90771191280 (.leaf 90711500880) (.leaf 90789098400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 87563258640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 85493067660 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81628026480 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 73019266320 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 54772763760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 151 33522128640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (151 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 16062686640, 16062686640, 23512048560, 23512048560, 38410772400, 38410772400, 51214363200, 54939044160, 54939044160, 60758858160, 60758858160, 66113087040, 66113087040, 84736491840, 84736491840, 90556305840, 90556305840, 110809258560, 110809258560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 151 18623404800 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 151 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 151 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 151 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 151 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 151 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 151 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 151 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 151 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 151 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 151 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 151 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 151 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 151 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 151 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 151 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 151 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 151 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 151 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 151 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 151 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 151 20 phases = true := by
  decide +kernel

theorem exactSample_62_151 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((151 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 151 (by decide) 33522128640 18623404800 phases ?_ phasesBound witnessGap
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
