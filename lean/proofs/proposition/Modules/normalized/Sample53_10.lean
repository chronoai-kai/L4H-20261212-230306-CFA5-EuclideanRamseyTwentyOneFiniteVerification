import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1293292000 (.node 775975200 (.node 465585120 (.node 332560800 (.leaf 193993800) .empty) (.leaf 634888800)) (.node 1163962800 (.leaf 1034633600) (.leaf 1225224000))) (.node 1551950400 (.node 1396755360 (.node 1330243200 (.leaf 1309458150) .empty) (.leaf 1422621200)) (.node 1810608800 (.leaf 1662804000) (.leaf 1862340480))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2993047200 (.node 2660486400 (.node 2539555200 (.node 2161645200 (.leaf 1939938000) .empty) (.leaf 2618916300)) (.node 2793510720 (.leaf 2764411650) (.leaf 2909907000))) (.node 3223281600 (.node 3063060000 (.leaf 3044210400) (.leaf 3103900800)) (.node 3402352800 (.leaf 3386073600) (.leaf 3581424000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1917115200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4444221600 (.node 4035071040 (.node 3971167200 (.node 3879876000 (.leaf 3724680960) .empty) (.leaf 3990729600)) (.node 4364860500 (.leaf 4190266080) (.leaf 4423058640))) (.node 5121436320 (.node 4849845000 (.leaf 4518914400) (.leaf 4988412000)) (.node 5431826400 (.leaf 5290740000) (.leaf 5690484800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6789783000 (.node 6466460000 (.node 6207801600 (.node 6078472400 (.leaf 5949143200) .empty) (.leaf 6318655200)) (.node 6572966400 (.leaf 6518191680) (.leaf 6595789200))) (.node 7420262850 (.node 7195406400 (.leaf 6817496400) (.leaf 7274767500)) (.node 7565758200 (.leaf 7449361920) (.leaf 7604556960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5819814000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3621217600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8380532160 (.node 8041924800 (.node 7759752000 (.node 7718911200 (.leaf 7700061600) .empty) (.leaf 7879132800)) (.node 8237275200 (.leaf 8058204000) (.leaf 8277068800))) (.node 8846117280 (.node 8690922240 (.node 8646580800 (.leaf 8535727200) .empty) (.leaf 8729721000)) (.node 9020711700 (.leaf 8962513560) (.leaf 9078909840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10346336000 (.node 9777287520 (.node 9556747200 (.node 9505696200 (.leaf 9174765600) .empty) (.leaf 9644263200)) (.node 9976824000 (.leaf 9946591200) (.leaf 10087677600))) (.node 10974506400 (.node 10604994400 (.leaf 10475665200) (.leaf 10863652800)) (.node 11174042880 (.leaf 11004739200) (.leaf 11228817600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9100072800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12260408160 (.node 11930618700 (.node 11776564800 (.node 11473347600 (.leaf 11445634200) .empty) (.leaf 11851257600)) (.node 12105213120 (.leaf 12076114050) (.leaf 12221609400))) (.node 12714055200 (.node 12415603200 (.leaf 12304749600) (.leaf 12534984000)) (.node 12932920000 (.leaf 12893126400) (.leaf 13036383360))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13755924000 (.node 13501968480 (.node 13346773440 (.node 13302432000 (.leaf 13191578400) .empty) (.leaf 13385572200)) (.node 13676562900 (.leaf 13531067550) (.leaf 13734761040))) (.node 14300114400 (.node 14161547400 (.leaf 13830616800) (.leaf 14212598400)) (.node 14602442400 (.leaf 14433138720) (.leaf 14632675200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13072197600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11307067200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7648898400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 31039008000 (.node 30554023500 (.node 30474662400 (.node 15131516400 (.leaf 15002187200) .empty) (.leaf 30495825360)) (.node 30928154400 (.leaf 30883812960) (.leaf 30947716800))) (.node 31874673600 (.node 31532810400 (.node 31516531200 (.leaf 31194203040) .empty) (.leaf 31695602400)) (.node 32008977000 (.leaf 31925836800) (.leaf 32053744800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 33056543520 (.node 32590958400 (.node 32280568320 (.node 32258397600 (.leaf 32154472350) .empty) (.leaf 32379328800)) (.node 32978946000 (.leaf 32757238800) (.leaf 33001768800))) (.node 33437476800 (.node 33256080000 (.leaf 33108275200) (.leaf 33366933600)) (.node 33496262800 (.leaf 33463930500) (.leaf 33522128640))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 32125373280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 34283995200 (.node 33693660000 (.node 33625592000 (.node 33609425850 (.leaf 33588640800) .empty) (.leaf 33638524920)) (.node 33884250400 (.leaf 33754921200) (.leaf 34142908800))) (.node 34918884000 (.node 34586323200 (.leaf 34453298880) (.leaf 34724890200)) (.node 35209874700 (.leaf 35151676560) (.leaf 35531496000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 36581688000 (.node 36188661600 (.node 35850054240 (.node 35694859200 (.leaf 35603568000) .empty) (.leaf 36172382400)) (.node 36415407600 (.leaf 36351453600) (.leaf 36530524800))) (.node 36914248800 (.node 36709596000 (.leaf 36664828200) (.leaf 36781224480)) (.node 37035180000 (.leaf 36936419520) (.leaf 37246809600))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 35584005600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 33549516000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 38119781700 (.node 37893455600 (.node 37712394720 (.node 37634797200 (.leaf 37505468000) .empty) (.leaf 37764126400)) (.node 38022784800 (.leaf 37911931200) (.leaf 38093328000))) (.node 38265277050 (.node 38205367200 (.leaf 38177979840) (.leaf 38244492000)) (.node 38410772400 (.leaf 38281443200) (.leaf 38939846400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 40350710400 (.node 39865725900 (.node 39574735200 (.node 39380741400 (.leaf 39242174400) .empty) (.leaf 39807527760)) (.node 40239856800 (.leaf 40187347200) (.leaf 40259419200))) (.node 41007304800 (.node 40807166400 (.leaf 40505905440) (.leaf 40844512800)) (.node 41186376000 (.leaf 41071258800) (.leaf 41204283120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 39109150080 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 42068941200 (.node 41592270720 (.node 41544518400 (.node 41437075680 (.leaf 41365447200) .empty) (.leaf 41570100000)) (.node 41902660800 (.leaf 41691031200) (.leaf 42025183200))) (.node 42549306800 (.node 42290648400 (.leaf 42161319200) (.leaf 42419977600)) (.node 42749179200 (.leaf 42678636000) (.leaf 42775632900))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 44036592600 (.node 43066623600 (.node 42921128250 (.node 42900343200 (.leaf 42861218400) .empty) (.leaf 42937294400)) (.node 43765001280 (.leaf 43595697600) (.leaf 43898025600))) (.node 44521577100 (.node 44376081750 (.leaf 44230586400) (.leaf 44463378960)) (.node 44747903200 (.leaf 44653845600) (.leaf 44895708000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 42833831040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 41320679400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 37413090000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14743528800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 45976530600 (.node 45663156000 (.node 45463017600 (.node 45228268800 (.leaf 45161756640) .empty) (.leaf 45500364000)) (.node 45842227200 (.leaf 45727110000) (.leaf 45860134320))) (.node 46248121920 (.node 46200369600 (.node 46092926880 (.leaf 46021298400) .empty) (.leaf 46225951200)) (.node 46681034400 (.leaf 46558512000) (.leaf 46724792400))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 47556194400 (.node 47405030400 (.node 47205158000 (.node 47075828800 (.leaf 46946499600) .empty) (.leaf 47334487200)) (.node 47489682240 (.leaf 47431484100) (.leaf 47517069600))) (.node 47916468600 (.node 47593145600 (.leaf 47576979450) (.leaf 47722474800)) (.node 48251548800 (.leaf 48064816800) (.leaf 48420852480))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 46817170400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 49551559200 (.node 49119230160 (.node 48886437600 (.node 48731242560 (.leaf 48553876800) .empty) (.leaf 49031932950)) (.node 49309696800 (.leaf 49177428300) (.leaf 49403754400))) (.node 50118868800 (.node 49817607840 (.leaf 49662412800) (.leaf 49884120000)) (.node 50382961200 (.leaf 50156215200) (.leaf 50498078400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 51473021600 (.node 50881802400 (.node 50748778080 (.node 50677149600 (.leaf 50632381800) .empty) (.leaf 50856220800)) (.node 51035292000 (.leaf 50903973120) (.leaf 51214363200))) (.node 52060881600 (.node 51731680000 (.leaf 51602350800) (.leaf 51990338400)) (.node 52145533440 (.leaf 52087335300) (.leaf 52212045600))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 50515985520 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 48518870400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 53687784150 (.node 53174721600 (.node 52907400000 (.node 52720668000 (.leaf 52572319800) .empty) (.leaf 53076703680)) (.node 53387093760 (.leaf 53209728000) (.leaf 53542288800))) (.node 54059605600 (.node 53965548000 (.node 53833279500 (.leaf 53775081360) .empty) (.leaf 54041130000)) (.node 54318264000 (.leaf 54207410400) (.leaf 54473459040))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 55333000800 (.node 55153929600 (.node 55012557600 (.node 54812066400 (.leaf 54774720000) .empty) (.leaf 55038812400)) (.node 55288233000 (.leaf 55171836720) (.leaf 55322467200))) (.node 55691143200 (.node 55537653600 (.leaf 55512072000) (.leaf 55559824320)) (.node 56128872800 (.leaf 55870214400) (.leaf 56258202000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 54539971200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 57376519200 (.node 56867896800 (.node 56743186500 (.node 56716732800 (.leaf 56646189600) .empty) (.leaf 56801384640)) (.node 57034177200 (.leaf 56956579680) (.leaf 57228171000))) (.node 58198140000 (.node 57865579200 (.leaf 57732554880) (.leaf 58042944960)) (.node 58343635350 (.leaf 58314536280) (.leaf 58430932560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 59694663600 (.node 59129310240 (.node 58696981200 (.node 58621399200 (.leaf 58489130700) .empty) (.leaf 58974115200)) (.node 59467917600 (.leaf 59195822400) (.leaf 59668408800))) (.node 59978318400 (.node 59827687920 (.leaf 59798588850) (.leaf 59944084200)) (.node 60167923200 (.leaf 59988852000) (.leaf 60346994400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 58456798400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 56387531200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 52378326000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 61523748000 (.node 61372584000 (.node 61043382400 (.node 60914053200 (.leaf 60784724000) .empty) (.leaf 61302040800)) (.node 61457235840 (.leaf 61399037700) (.leaf 61506244800))) (.node 62521430400 (.node 62032370400 (.node 61884022200 (.leaf 61612430880) .empty) (.leaf 62388406080)) (.node 62698796160 (.leaf 62580117600) (.leaf 62853991200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 64184234400 (.node 63629966400 (.node 63277250400 (.node 63112649600 (.leaf 63086783760) .empty) (.leaf 63352832400)) (.node 63851673600 (.leaf 63785161440) (.leaf 64123768800))) (.node 64483539120 (.node 64350514800 (.leaf 64308944700) (.leaf 64454440050)) (.node 64634169600 (.leaf 64599935400) (.leaf 64644703200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 62999486550 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 65880294480 (.node 65311246000 (.node 65002845600 (.node 64923258400 (.leaf 64823774400) .empty) (.leaf 65181916800)) (.node 65569904400 (.leaf 65440575200) (.leaf 65699233600))) (.node 66113087040 (.node 66028435200 (.leaf 65957892000) (.leaf 66054888900)) (.node 66179599200 (.leaf 66162096000) (.leaf 66268282080))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 67999932000 (.node 67354647360 (.node 67177281600 (.node 67086583200 (.leaf 66578672160) .empty) (.leaf 67235968800)) (.node 67768500800 (.leaf 67509842400) (.leaf 67933101600))) (.node 68479811400 (.node 68285817600 (.leaf 68008683600) (.leaf 68441012640)) (.node 68840085600 (.leaf 68507524800) (.leaf 68964795900))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 66539873400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 64793929200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 69967097200 (.node 69479625600 (.node 69290020800 (.node 69255786600 (.leaf 69139390320) .empty) (.leaf 69449780400)) (.node 69658696800 (.leaf 69579109600) (.leaf 69837768000))) (.node 70355084800 (.node 70096426400 (.leaf 70016839200) (.leaf 70225755600)) (.node 70536145680 (.leaf 70419749400) (.leaf 70613743200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 71742434400 (.node 70924133280 (.node 70768938240 (.node 70710740100 (.leaf 70684286400) .empty) (.leaf 70835450400)) (.node 71234523360 (.leaf 71195724600) (.leaf 71666852400))) (.node 72165693600 (.node 71891820000 (.leaf 71833132800) (.leaf 72010498560)) (.node 72655783200 (.leaf 72588952800) (.leaf 72664534800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 70652541960 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 74105631600 (.node 73620647100 (.node 73407253920 (.node 73163376000 (.leaf 73135662600) .empty) (.leaf 73495936800)) (.node 73795241520 (.leaf 73766142450) (.leaf 73911637800))) (.node 74493619200 (.node 74234960800 (.leaf 74135476800) (.leaf 74314548000)) (.node 74672690400 (.leaf 74622948400) (.leaf 74752277600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 75491301600 (.node 75269594400 (.node 75191996880 (.node 75075600600 (.leaf 75010936000) .empty) (.leaf 75221095950)) (.node 75366591300 (.leaf 75340137600) (.leaf 75424789440))) (.node 76322703600 (.node 75851575800 (.leaf 75579984480) (.leaf 75890374560)) (.node 76547671200 (.leaf 76398285600) (.leaf 76821544800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 74881606800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 73096863840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 69110291250 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 60526065600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 45006561600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 10 26702676000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 71891820000 =
      [0, 1780178400, 10133323200, 14515300800, 16158542400, 17801784000, 28072044000, 29167538400, 35329694400, 35877441600, 37931493600, 45326080800, 49160311200, 49160311200, 75862987200, 79149470400, 93664771200, 98594496000, 101744042400, 104482778400, 122969246400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 10 71891820000 = 26702676000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 10 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 10 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 10 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 10 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 10 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 10 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 10 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 10 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 10 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 10 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 10 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 10 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 10 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 10 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 10 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 10 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 10 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 10 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 10 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 10 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 10 20 phases = true := by
  decide +kernel

theorem exactSample_53_10 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((26702676000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 10 (by decide) 26702676000 71891820000 phases ?_ phasesBound witnessGap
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
