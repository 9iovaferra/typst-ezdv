// DERIVATIVES
// In a way that is hopefully intuitive, the basic usage is that both
// the function and variables are passed simply separated by a comma.
// If a single arguments is passed, it will be interpreted as a variable
//    e.g. odv(x) will result in d/dx
// If more than one are passed, the first argument is ALWAYS interpreted
// as the function of which the derivative is to be represented,
//    e.g. odv(f, x) will result in df/dx
//    e.g. pdv(f, x, y) will result in pf/pxpy
// If passed normally, orders add up (both numerical and not).
//    e.g. pdv(f, x^k, y^2) will result in p^(k+2)f/px^k py^2
// If arguments are passed as strings, they will be interpreted literally:
//    e.g. odv("x^2") will result in d/dx^2 and NOT d^2/dx^2.
// To pass more than one variable without the function at the numerator,
// simply add an empty argument at the beginning (i.e. no function):
//    e.g. pdv(, x, y) will result in p/pxpy
//
// TODO: pdv(x_3^2) -> p/px^2 (base is discarded) 
#let _pdv-parser(..sink) = {
  let args = sink.pos()
  let func = none
  let vars = () // Will be ((base, exp), ...)
  let hov = 0 // Higher order variables (order > 1)
  let ord = none
  
  if args.len() == 1 {
    vars = args
  } else {
    func = args.first()
    vars = args.slice(1)
  }
  for (i, var) in vars.enumerate() {
    if type(var) in (symbol, str) {
      // If passed as string interpret literally
      vars.at(i) = (var, "")
    }
    if type(var) == content {
      if var.has("text") {  // Get the base
        vars.at(i) = (var.text, "")
      } else {
        vars.at(i) = (var.base.text, "")
      }
      if var.has("b") {  // Recover subscript
        vars.at(i).first() += ("_" + var.b.text)
      }
      if var.has("t") and var.t != [1] {  // Parse superscript
        if var.t.has("text") {
          vars.at(i).last() = var.t.text
          if vars.at(i).last().contains(regex("^\d+")) {  // If digits only
            hov += int(var.t.text)
          }
        } else {
          vars.at(i).last() = var.t.children.map(x => x.text).join()
        }
      }
    }
  }
  ord = vars.len() + hov

  return (func, vars, ord)
}

#let pdv(..sink) = {  // Leibniz notation
  let (func, vars, ord) = _pdv-parser(..sink)
  if ord <= 1 { ord = "" }
  ord = (
    str(ord),
    vars.map(x => // Only non-numerical orders (e.g. x^k)
      x.at(1)).filter(v => v.contains(regex("[^\d]"))
    ),
  ).filter(o => o != "").flatten() // Remove blank elements
  for (i, (var, deg)) in vars.enumerate() {
    vars.at(i) = $partial #eval("$" + var + "$")^#eval("$" + deg + "$")$
  }
  $(partial #func^#eval("$" + ord.join("+") + "$"))/(#vars.join())$
}

#let ipdv(..sink) = {  // Inline
  let (func, vars, ord) = _pdv-parser(..sink)
  for (i, (var, deg)) in vars.enumerate() {
    vars.at(i) = $partial#eval("$" + var + "$")^#eval("$" + deg + "$")$
  }

$partial #func slash #vars.join()$
}

#let spdv(..sink) = {  // D-notation
  let (func, vars, ord) = _pdv-parser(..sink)
  for (i, (var, deg)) in vars.enumerate() {
    vars.at(i) = $partial_#eval("$" + var + "$")^#eval("$" + deg + "$")$
  }
  
  $#vars.join() #func$
}

#let _odv-parser(..sink) = {
  let args = sink.pos()
  let var = none
  let func = none
  let ord = none

  assert(
    args.len() <= 2,
    message: "can only have one or two arguments!"
  )
  
  if args.len() == 1 {
    var = args.first()
  } else {
    func = args.first()
    var = args.last()
  }
  if type(var) == str {
    var = eval("$" + var + "$")
  } else if type(var) == content and var.has("t") {
    ord = var.t
    var = var.base
  }
  if ord == [1] { ord = none }
  
  return (func, var, ord)
}

#let odv(eval: none, ..sink) = {  // Leibniz notation
  let (func, var, ord) = _odv-parser(..sink)
  let deriv = $(dif^#ord #func)/(dif #var^#ord)$
  if eval != none {
    $lr(#deriv|)_(#eval)$
  } else { deriv }
}

#let iodv(..sink) = {  // Inline
  let (func, var, ord) = _odv-parser(..sink)
  $dif^#ord #func slash dif #var^#ord$
}

