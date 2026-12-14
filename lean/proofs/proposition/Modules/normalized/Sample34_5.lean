import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 498841200 (.node 232792560 (.node 129329200 (.leaf 0) (.leaf 166280400)) (.node 387987600 (.leaf 332560800) (.leaf 465585120))) (.node 698377680 (.node 581981400 (.leaf 551350800) (.leaf 665121600)) (.node 805820400 (.leaf 775975200) (.leaf 831402000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1587222000 (.node 1396755360 (.node 1319157840 (.leaf 1163962800) (.leaf 1343034000)) (.node 1454953500 (.leaf 1422621200) (.leaf 1551950400))) (.node 1862340480 (.node 1745944200 (.leaf 1662804000) (.leaf 1798851600)) (.node 2010481200 (.leaf 1939938000) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1034633600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2793510720 (.node 2494206000 (.node 2327925600 (.leaf 2238390000) (.leaf 2457254800)) (.node 2660486400 (.leaf 2560718160) (.leaf 2715913200))) (.node 3103900800 (.node 2879276400 (.leaf 2826766800) (.leaf 3026303280)) (.node 3159327600 (.leaf 3133746000) (.leaf 3491888400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4073869800 (.node 3750546800 (.node 3670959600 (.leaf 3658168800) (.leaf 3724680960)) (.node 3879876000 (.leaf 3782879100) (.leaf 3990729600))) (.node 4338406800 (.node 4190266080 (.leaf 4126777200) (.leaf 4267863600)) (.node 4550036400 (.leaf 4423058640) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3647083440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2222110800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5103529200 (.node 4822131600 (.node 4717112400 (.leaf 4655851200) (.leaf 4785180400)) (.node 4988412000 (.leaf 4888643760) (.leaf 5043838800))) (.node 5354228880 (.node 5154692400 (.leaf 5121436320) (.leaf 5173168000)) (.node 5819814000 (.leaf 5431826400) (.leaf 5986094400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6595789200 (.node 6207801600 (.node 6078472400 (.leaf 6052606560) (.leaf 6110804700)) (.node 6401795400 (.leaf 6318655200) (.leaf 6454702800))) (.node 6817496400 (.node 6692786100 (.leaf 6666332400) (.leaf 6750984240)) (.node 6894241200 (.leaf 6877962000) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5998885200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7449361920 (.node 7216569360 (.node 7113106000 (.leaf 7045038000) (.leaf 7150057200)) (.node 7371764400 (.leaf 7316337600) (.leaf 7431454800))) (.node 7759752000 (.node 7501093600 (.leaf 7482618000) (.leaf 7682154480)) (.node 7889081200 (.leaf 7837349520) (.leaf 8147739600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8994258000 (.node 8729721000 (.node 8380532160 (.leaf 8326810800) (.leaf 8406398000)) (.node 8882874000 (.leaf 8782628400) (.leaf 8923714800))) (.node 9205887600 (.node 9078909840 (.leaf 9020711700) (.leaf 9145422000)) (.node 9311702400 (.leaf 9222166800) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8314020000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6983776800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4566315600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9810543600 (.node 9644263200 (.node 9544494960 (.leaf 9477982800) (.leaf 9570360800)) (.node 9759380400 (.leaf 9699690000) (.leaf 9777287520))) (.node 10165275120 (.node 10010080080 (.leaf 9829019200) (.leaf 10087677600)) (.node 10475665200 (.leaf 10217006800) (.leaf 10641945600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11348637300 (.node 11191950000 (.node 10734323600 (.leaf 10708457760) (.leaf 11057646600)) (.node 11251640400 (.leaf 11210799600) (.leaf 11322183600))) (.node 11639628000 (.node 11473347600 (.leaf 11406835440) (.leaf 11533813200)) (.node 11805908400 (.leaf 11745442800) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10654736400 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12338005680 (.node 12087306000 (.node 11972188800 (.leaf 11898286400) (.leaf 12027615600)) (.node 12138469200 (.leaf 12105213120) (.leaf 12221609400))) (.node 12570798240 (.node 12493200720 (.leaf 12415603200) (.leaf 12544932400)) (.node 12969871200 (.leaf 12803590800) (.leaf 12982662000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 13650109200 (.node 13191578400 (.node 13062249200 (.leaf 13048635600) (.leaf 13113980880)) (.node 13519875600 (.leaf 13385572200) (.leaf 13579566000))) (.node 13861738800 (.node 13734761040 (.leaf 13676562900) (.leaf 13801273200)) (.node 14073368400 (.leaf 13967553600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13036383360 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11872420560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 14821126320 (.node 14415231600 (.node 14226212000 (.leaf 14200346160) (.leaf 14355541200)) (.node 14549535000 (.leaf 14466394800) (.leaf 14743528800))) (.node 15131516400 (.node 14898723840 (.leaf 14872858000) (.leaf 14965236000)) (.node 15310587600 (.leaf 15297796800) (.leaf 15364308960))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 16004488500 (.node 15713497800 (.node 15441906480 (.leaf 15390174800) (.leaf 15519504000)) (.node 15907491600 (.leaf 15847801200) (.leaf 15978034800))) (.node 16295479200 (.node 16129198800 (.leaf 16062686640) (.leaf 16189664400)) (.node 32908402800 (.leaf 32680494000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 15376561200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 33496262800 (.node 33256080000 (.node 33120032400 (.leaf 33056543520) (.leaf 33172939800)) (.node 33366933600 (.leaf 33331662000) (.leaf 33463930500))) (.node 33754921200 (.node 33575850000 (.leaf 33522128640) (.leaf 33599726160)) (.node 33884250400 (.leaf 33877443600) (.leaf 34087482000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 34586323200 (.node 34272238000 (.node 34220506320 (.leaf 34142908800) (.leaf 34253762400)) (.node 34420042800 (.leaf 34336902600) (.leaf 34453298880))) (.node 34918884000 (.node 34752603600 (.leaf 34686091440) (.leaf 34789554800)) (.node 35236328400 (.leaf 35008419600) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 34113063600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 32978946000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14133834000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9417517200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35791856100 (.node 35545633200 (.node 35447958000 (.leaf 35384469120) (.leaf 35500865400)) (.node 35659587600 (.leaf 35584005600) (.leaf 35694859200))) (.node 36082846800 (.node 35927651760 (.leaf 35850054240) (.leaf 35953517600)) (.node 36212176000 (.leaf 36205369200) (.leaf 36315639360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36747968400 (.node 36548431920 (.node 36440989200 (.leaf 36415407600) (.leaf 36470834400)) (.node 36600163600 (.leaf 36581688000) (.leaf 36664828200))) (.node 37117480400 (.node 37014017040 (.leaf 36781224480) (.leaf 37080529200)) (.node 37336345200 (.leaf 37246809600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36373837500 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37987513200 (.node 37775883600 (.node 37634797200 (.leaf 37579370400) (.leaf 37712394720)) (.node 37873558800 (.leaf 37828791000) (.leaf 37911931200))) (.node 38255577360 (.node 38043205200 (.leaf 38022784800) (.leaf 38199142800)) (.node 38410772400 (.leaf 38281443200) (.leaf 38643564960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 39075894000 (.node 38876357520 (.node 38768914800 (.leaf 38743333200) (.leaf 38798760000)) (.node 38928089200 (.leaf 38909613600) (.leaf 38992753800))) (.node 39497137680 (.node 39341942640 (.leaf 39109150080) (.leaf 39445406000)) (.node 39664270800 (.leaf 39574735200) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 38701763100 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37564254000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 40350710400 (.node 40156716600 (.node 40040320320 (.leaf 39962722800) (.leaf 40103809200)) (.node 40239856800 (.leaf 40201484400) (.leaf 40315438800))) (.node 40609368800 (.node 40527068400 (.leaf 40371130800) (.leaf 40583502960)) (.node 40971490560 (.leaf 40738698000) (.leaf 41029688700))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 41437075680 (.node 41237539200 (.node 41126685600 (.leaf 41096840400) (.leaf 41204283120)) (.node 41320679400 (.leaf 41256014800) (.leaf 41403819600))) (.node 41825063280 (.node 41669868240 (.leaf 41634054000) (.leaf 41773331600)) (.node 42208966800 (.leaf 41902660800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 41071258800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 43066623600 (.node 42529410000 (.node 42368245920 (.leaf 42290648400) (.leaf 42431734800)) (.node 42678636000 (.leaf 42643364400) (.leaf 42854994000))) (.node 43399184400 (.node 43299416160 (.leaf 43232904000) (.leaf 43357614300)) (.node 43454611200 (.leaf 43424766000) (.leaf 43532208720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 44152988880 (.node 43765001280 (.node 43648605000 (.leaf 43583940400) (.leaf 43731745200)) (.node 43997793840 (.leaf 43961979600) (.leaf 44101257200))) (.node 44618574000 (.node 44536892400 (.leaf 44230586400) (.leaf 44563147200)) (.node 44747903200 (.leaf 44696171520) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 43565464800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 42235221600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 39907296000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 45627341760 (.node 45006561600 (.node 44857335600 (.leaf 44773769040) (.leaf 44971290000)) (.node 45394549200 (.leaf 45182919600) (.leaf 45560829600))) (.node 45782536800 (.node 45727110000 (.leaf 45685539900) (.leaf 45752691600)) (.node 45893390400 (.leaf 45860134320) (.leaf 45911866000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 46891072800 (.node 46374728400 (.node 46267521300 (.leaf 46059670800) (.leaf 46289905200)) (.node 46480914480 (.leaf 46429182800) (.leaf 46558512000))) (.node 47101694640 (.node 47024097120 (.leaf 46946499600) (.leaf 47075828800)) (.node 47299215600 (.leaf 47185261200) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 45976530600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 48304456200 (.node 47955267360 (.node 47722474800 (.leaf 47510845200) (.leaf 47888755200)) (.node 48188059920 (.leaf 48055035600) (.leaf 48239791600))) (.node 48702654000 (.node 48595446900 (.leaf 48387596400) (.leaf 48617830800)) (.node 48808840080 (.leaf 48757108400) (.leaf 48886437600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 49662412800 (.node 49403754400 (.node 49274425200 (.leaf 49218998400) (.leaf 49352022720)) (.node 49513186800 (.leaf 49429620240) (.leaf 49627141200))) (.node 50283192960 (.node 50050400400 (.leaf 49838770800) (.leaf 50216680800)) (.node 50515985520 (.leaf 50382961200) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 49145096000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 47334487200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 51473021600 (.node 50945756400 (.node 50632381800 (.leaf 50567717200) (.leaf 50923372500)) (.node 51136765680 (.leaf 51085034000) (.leaf 51214363200))) (.node 51757545840 (.node 51602350800 (.leaf 51546924000) (.leaf 51679948320)) (.node 51841112400 (.leaf 51796344600) (.leaf 51861009200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 52589955600 (.node 52145533440 (.node 51990338400 (.leaf 51955066800) (.leaf 52045765200)) (.node 52378326000 (.leaf 52166696400) (.leaf 52544606400))) (.node 52843911120 (.node 52710886800 (.leaf 52611118560) (.leaf 52766313600)) (.node 52895642800 (.leaf 52868415600) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 51912740880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 54085471440 (.node 53542288800 (.node 53251298100 (.leaf 53154301200) (.leaf 53273682000)) (.node 53810895600 (.leaf 53800947200) (.leaf 53930276400))) (.node 54318264000 (.node 54188934800 (.leaf 54124270200) (.leaf 54240666480)) (.node 54473459040 (.leaf 54373690800) (.leaf 54494622000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 55223568400 (.node 54939044160 (.node 54872532000 (.leaf 54706251600) (.leaf 54917881200)) (.node 55094239200 (.leaf 55038812400) (.leaf 55171836720))) (.node 55579223700 (.node 55327031760 (.leaf 55288233000) (.leaf 55482226800)) (.node 55870214400 (.leaf 55601607600) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 54539971200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 52960307400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 50540490000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 44759660400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 35306871600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 34 5 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 16295479200 =
      [0, 0, 18623404800, 18623404800, 19787367600, 19787367600, 32590958400, 32590958400, 37246809600, 41902660800, 41902660800, 47722474800, 47722474800, 61690028400, 61690028400, 66345879600, 66345879600, 74493619200, 74493619200, 75657582000, 75657582000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 5 16295479200 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 34 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 34 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 34 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 34 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 34 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 34 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 34 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 34 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 34 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 34 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 34 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 34 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 34 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 34 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 34 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 34 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 34 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 34 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 34 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 34 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 34 5 20 phases = true := by
  decide +kernel

theorem exactSample_34_5 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 34 5 (by decide) 18623404800 16295479200 phases ?_ phasesBound witnessGap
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
